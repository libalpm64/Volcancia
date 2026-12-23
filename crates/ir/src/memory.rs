//! Byte-addressed, bounded guest memory. No guest address is a host pointer.
use std::collections::BTreeMap;

use anyhow::{Context, Result, ensure};

use super::{Bits, Type};

const MAX_BYTES: usize = 1 << 20;

#[derive(Debug)]
struct Byte {
    bits: Bits,
    writable: bool,
}

/// Immutable initial state. Each execution gets its own write overlay.
#[derive(Debug, Default)]
pub struct Snapshot {
    bytes: BTreeMap<u64, Byte>,
    // Keep adjacent mappings distinct, including adjacent writable spans.
    regions: BTreeMap<u64, (u64, bool)>,
}

impl Snapshot {
    pub(super) fn region(&self, address: u64, size: u8) -> Option<(u64, u64, bool)> {
        let (&start, &(last, writable)) = self.regions.range(..=address).next_back()?;
        (address.checked_add(u64::from(size) - 1)? <= last).then_some((start, last, writable))
    }

    /// Map a read-only initialized span.
    pub fn insert(&mut self, address: u64, bytes: &[u8]) -> Result<()> {
        self.map(address, bytes.len(), Some(bytes), false)
    }

    /// Read-only evidence with a per-byte bit mask. Unobserved bits stay unknown.
    pub fn insert_masked(&mut self, address: u64, bytes: &[u8], known: &[u8]) -> Result<()> {
        ensure!(
            bytes.len() == known.len(),
            "snapshot byte and mask lengths differ"
        );
        self.insert(address, bytes)?;
        for (byte, &mask) in self.bytes.range_mut(address..).map(|(_, v)| v).zip(known) {
            byte.bits.known = u64::from(mask);
            byte.bits.value &= byte.bits.known;
        }
        Ok(())
    }

    /// Map initialized bytes which may be overwritten during an IR run.
    pub fn insert_writable(&mut self, address: u64, bytes: &[u8]) -> Result<()> {
        self.map(address, bytes.len(), Some(bytes), true)
    }

    /// Reserve writable space without inventing initial values for its bytes.
    pub fn scratch(&mut self, address: u64, size: usize) -> Result<()> {
        self.map(address, size, None, true)
    }

    fn map(
        &mut self,
        address: u64,
        size: usize,
        initial: Option<&[u8]>,
        writable: bool,
    ) -> Result<()> {
        ensure!(size != 0, "empty snapshot span");
        ensure!(
            size <= MAX_BYTES - self.bytes.len(),
            "snapshot exceeds 1 MiB"
        );
        let last = address
            .checked_add((size - 1) as u64)
            .context("snapshot span wraps")?;
        ensure!(
            self.bytes.range(address..=last).next().is_none(),
            "overlapping snapshot span at {address:#x}"
        );
        self.regions.insert(address, (last, writable));
        self.bytes
            .extend((address..=last).enumerate().map(|(i, at)| {
                let bits = initial
                    .map(|data| Bits {
                        value: u64::from(data[i]),
                        known: 0xff,
                    })
                    .unwrap_or_default();
                (at, Byte { bits, writable })
            }));
        Ok(())
    }
}

pub(super) struct Memory<'a> {
    initial: &'a Snapshot,
    pub written: BTreeMap<u64, Bits>,
}

impl<'a> Memory<'a> {
    pub fn new(initial: &'a Snapshot) -> Self {
        Self {
            initial,
            written: BTreeMap::new(),
        }
    }

    pub fn load(&self, address: u64, ty: Type) -> Result<Bits> {
        let mut result = Bits::default();
        for offset in 0..ty.bits() / 8 {
            let at = address
                .checked_add(u64::from(offset))
                .context("load wraps")?;
            let byte = self
                .written
                .get(&at)
                .or_else(|| self.initial.bytes.get(&at).map(|v| &v.bits))
                .with_context(|| format!("missing snapshot byte {at:#x}"))?;
            result.value |= byte.value << (8 * offset);
            result.known |= byte.known << (8 * offset);
        }
        Ok(result)
    }

    pub fn require_writable(&self, address: u64, size: u8) -> Result<()> {
        let last = address
            .checked_add(u64::from(size) - 1)
            .context("store wraps")?;
        // Check the entire write before changing any byte, including stores
        // that straddle two different mappings.
        for at in address..=last {
            let byte = self
                .initial
                .bytes
                .get(&at)
                .with_context(|| format!("missing writable byte {at:#x}"))?;
            ensure!(byte.writable, "write to read-only byte {at:#x}");
        }
        Ok(())
    }

    pub fn store(&mut self, address: u64, ty: Type, bits: Bits) -> Result<()> {
        self.require_writable(address, ty.bits() / 8)?;
        for offset in 0..ty.bits() / 8 {
            let at = address + u64::from(offset);
            self.written.insert(
                at,
                Bits {
                    value: (bits.value >> (8 * offset)) & 0xff,
                    known: (bits.known >> (8 * offset)) & 0xff,
                },
            );
        }
        Ok(())
    }
}
