//! Image-specific, caller-supplied assumptions. This module never infers
//! a callback from its displacement or resolves a runtime address.
use super::*;

#[derive(Clone, Copy, Debug, Serialize, serde::Deserialize, PartialEq, Eq, PartialOrd, Ord)]
#[serde(rename_all = "snake_case")]
pub enum CallbackWhen {
    EaxZero,
    EaxNonzero,
    NormalReturn,
}

#[derive(Clone, Debug, Serialize, serde::Deserialize, PartialEq, Eq, PartialOrd, Ord)]
#[serde(deny_unknown_fields)]
pub struct CallbackContract {
    pub owner: u32,
    pub site: u32,
    pub interface: String,
    /// One-based Win64 register argument pointing at the first written byte.
    pub argument: u8,
    pub when: CallbackWhen,
    /// Use exactly one of a fixed width and a positive int byte count.
    pub bytes: Option<u16>,
    pub length_argument: Option<u8>,
}

impl CallbackContract {
    pub fn validate(&self) -> Result<()> {
        ensure!(
            self.site >= self.owner
                && !self.interface.trim().is_empty()
                && (1..=4).contains(&self.argument),
            "invalid callback binding"
        );
        ensure!(
            match (self.bytes, self.length_argument) {
                (Some(1..=1024), None) => true,
                (None, Some(n @ 1..=4)) => n != self.argument,
                _ => false,
            },
            "invalid callback extent"
        );
        Ok(())
    }

    pub(super) fn effect(&self, path: &Path, inputs: &Inputs) -> Option<(u16, Summary)> {
        let arg = self.argument.checked_sub(1)?;
        let len = match self.bytes {
            Some(len) => len,
            None => {
                let name = ["ecx", "edx", "r8d", "r9d"][usize::from(self.length_argument? - 1)];
                let n = path.operand(Register { name, bits: 32 })?;
                u16::try_from(n).ok().filter(|n| (1..=1024).contains(n))?
            }
        };
        inputs.stack[arg as usize]?;
        if inputs.available[arg as usize]? < i32::from(len) {
            return None;
        }
        let writes = (0..i32::from(len)).map(|off| (arg, off)).collect();
        // Do not infer a return constant, preserved memory or any bound
        // on other writes. The failure class may contain any error code.
        let mut summary = Summary::default();
        match self.when {
            CallbackWhen::NormalReturn => {
                summary.cases.insert(None, writes);
            }
            CallbackWhen::EaxZero => {
                summary.zero_eax = Some(writes);
                summary.nonzero = Some(Bytes::new());
            }
            CallbackWhen::EaxNonzero => {
                summary.nonzero = Some(writes);
                summary.zero_eax = Some(Bytes::new());
            }
        }
        Some((len, summary))
    }
}

impl Predicate {
    pub(super) fn eax_zero() -> Self {
        Self {
            place: Place::Register(0),
            width: 32,
            rhs: 0,
        }
    }
}
