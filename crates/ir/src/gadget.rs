//! Exact block-local recognition. No search through raw, unreachable bytes.
use crate::{
    cfg::{Graph, Located},
    x64::{Decoded, Flow, Operand},
};
use serde::Serialize;

#[derive(Debug, Clone, Serialize)]
pub struct FlagGadget {
    pub start_rva: u32,
    pub lahf_rva: u32,
    pub sahf_rva: u32,
    pub end_rva: u32,
    pub condition: String,
    pub ah: u8,
    pub cx: u16,
    pub mask: u8,
    pub initial_rotation: Option<u8>,
    pub stages: Vec<FlagStage>,
    pub saved_ah: Option<i32>,
    pub saved_cx: Option<i32>,
    pub restores: [i32; 2],
}
#[derive(Debug, Clone, Serialize)]
pub struct FlagStage {
    pub or_rva: u32,
    pub slot: i32,
    pub rotate: u8,
}
fn reg(o: Operand, r: &str) -> bool {
    matches!(o,Operand::Register{name,..} if name==r)
}
fn offset(o: Operand, width: u16) -> Option<i32> {
    match o {
        Operand::Memory {
            base: Some("rsp"),
            index: None,
            segment: None,
            bits,
            address_bits: 64,
            displacement,
            ..
        } if bits == width => Some(displacement),
        _ => None,
    }
}
fn immediate(i: &Decoded, name: &str, dst: &str) -> Option<u64> {
    match i.operands.as_slice() {
        [a, Operand::Immediate { raw, .. }] if i.mnemonic == name && reg(*a, dst) => Some(*raw),
        [a, Operand::Constant { value }] if i.mnemonic == name && reg(*a, dst) => {
            Some(u64::from(*value))
        }
        _ => None,
    }
}

pub(super) fn recognize(ins: &[Located], n: usize) -> Option<FlagGadget> {
    let first = n.checked_sub(3)?;
    let inst = |j: usize| ins.get(j).map(|i| &i.instruction);
    if inst(n)?.mnemonic != "lahf" {
        return None;
    }
    let ah = immediate(inst(first)?, "mov", "ah")? as u8;
    let cx = immediate(inst(first + 1)?, "mov", "cx")? as u16;
    let cmov = inst(first + 2)?;
    let condition = cmov.mnemonic.strip_prefix("cmov")?;
    if !matches!(cmov.operands.as_slice(),[a,b] if reg(*a,"cx") && reg(*b,"ax")) {
        return None;
    }
    let mask = immediate(inst(n + 1)?, "and", "ah")? as u8;
    let mut j = n + 2;
    let initial_rotation = immediate(inst(j)?, "ror", "ah").map(|v| v as u8);
    j += usize::from(initial_rotation.is_some());
    let mut stages = Vec::new();
    while inst(j)?.mnemonic == "or" && stages.len() < 8 {
        let [a, b] = inst(j)?.operands.as_slice() else {
            return None;
        };
        if !reg(*a, "ah") {
            return None;
        }
        let rotate = immediate(inst(j + 1)?, "ror", "ah")? as u8;
        stages.push(FlagStage {
            or_rva: ins[j].rva,
            slot: offset(*b, 8)?,
            rotate,
        });
        j += 2;
    }
    if stages.is_empty()
        || immediate(inst(j)?, "and", "cx")? != 0x8000
        || inst(j + 1)?.mnemonic != "dec"
        || !matches!(inst(j+1)?.operands.as_slice(),[a] if reg(*a,"cx"))
        || inst(j + 2)?.mnemonic != "sahf"
    {
        return None;
    }
    let stack = |k: usize, r: &str, bits, save| {
        let i = inst(k)?;
        if i.mnemonic != "mov" {
            return None;
        }
        let [a, b] = i.operands.as_slice() else {
            return None;
        };
        let (a, b) = if save { (b, a) } else { (a, b) };
        if reg(*a, r) { offset(*b, bits) } else { None }
    };
    let restores = [
        stack(j + 3, "ah", 8, false)?,
        stack(j + 4, "cx", 16, false)?,
    ];
    let saved_ah = first.checked_sub(2).and_then(|k| stack(k, "ah", 8, true));
    let saved_cx = first.checked_sub(1).and_then(|k| stack(k, "cx", 16, true));
    if saved_ah.is_some_and(|o| o != restores[0])
        || saved_cx.is_some_and(|o| o != restores[1])
        || ins[first..=j + 4]
            .iter()
            .any(|i| i.instruction.flow != Flow::Next || i.instruction.modifier.is_some())
    {
        return None;
    }
    Some(FlagGadget {
        start_rva: ins[first].rva,
        lahf_rva: ins[n].rva,
        sahf_rva: ins[j + 2].rva,
        end_rva: ins[j + 4].rva.checked_add(u32::from(inst(j + 4)?.len))?,
        condition: condition.into(),
        ah,
        cx,
        mask,
        initial_rotation,
        stages,
        saved_ah,
        saved_cx,
        restores,
    })
}

pub fn flag_gadgets(g: &Graph) -> Vec<FlagGadget> {
    g.blocks
        .iter()
        .flat_map(|b| {
            b.instructions.iter().enumerate().filter_map(|(i, v)| {
                if v.instruction.mnemonic == "lahf" {
                    recognize(&b.instructions, i)
                } else {
                    None
                }
            })
        })
        .collect()
}
