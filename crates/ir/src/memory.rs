//! Byte-addressed, bounded guest memory. No guest address is a host pointer.
use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context, Result, ensure};

use super::{Bits, Type};

const MAX_BYTES: usize = 1 << 20;

/// A resource stop is inconclusive, never a semantic mismatch.
#[derive(Debug, serde::Serialize)]
pub struct BudgetExceeded {
    pub resource: &'static str,
    pub limit: u64,
    pub location: String,
}

impl std::fmt::Display for BudgetExceeded {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "verification incomplete, {} exhausted at {} (limit {})",
            self.resource, self.location, self.limit
        )
    }
}
impl std::error::Error for BudgetExceeded {}

/// Initial byte at an arbitrary guest offset, independent of access order.
#[derive(Clone, Copy, Debug)]
pub struct BytePattern {
    pub seed: u8,
    pub stride: u8,
}
impl BytePattern {
    pub fn at(self, offset: u64) -> u8 {
        (offset as u8)
            .wrapping_mul(self.stride)
            .wrapping_add(self.seed)
    }
}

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
    patterns: BTreeMap<u64, BytePattern>,
    sparse_limit: u64,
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

    /// Reserve a generated, writable span without materializing its contents.
    /// All sparse spans share one distinct-byte budget per execution.
    pub fn with_sparse_budget(limit: u64) -> Self {
        Self {
            sparse_limit: limit,
            ..Self::default()
        }
    }

    pub fn map_pattern(&mut self, address: u64, size: u64, pattern: BytePattern) -> Result<()> {
        self.reserve(address, size, true)?;
        self.patterns.insert(address, pattern);
        Ok(())
    }

    fn reserve(&mut self, address: u64, size: u64, writable: bool) -> Result<()> {
        let last = address
            .checked_add(size.checked_sub(1).context("empty snapshot span")?)
            .context("snapshot span wraps")?;
        ensure!(
            self.regions
                .range(..=last)
                .next_back()
                .is_none_or(|(_, (end, _))| *end < address),
            "overlapping snapshot span at {address:#x}"
        );
        self.regions.insert(address, (last, writable));
        Ok(())
    }

    fn pattern_byte(&self, at: u64) -> Option<u8> {
        let (base, _, _) = self.region(at, 1)?;
        Some(self.patterns.get(&base)?.at(at - base))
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
        self.reserve(address, size as u64, writable)?;
        self.bytes.extend(
            (address..=address + (size as u64 - 1))
                .enumerate()
                .map(|(i, at)| {
                    let bits = initial
                        .map(|data| Bits {
                            value: u64::from(data[i]),
                            known: 0xff,
                        })
                        .unwrap_or_default();
                    (at, Byte { bits, writable })
                }),
        );
        Ok(())
    }
}

pub(super) struct Memory<'a> {
    initial: &'a Snapshot,
    pub written: BTreeMap<u64, Bits>,
    touched: BTreeSet<u64>,
}

impl<'a> Memory<'a> {
    pub fn new(initial: &'a Snapshot) -> Self {
        Self {
            initial,
            written: BTreeMap::new(),
            touched: BTreeSet::new(),
        }
    }

    fn touch(&mut self, at: u64) -> Result<()> {
        if self.touched.len() as u64 >= self.initial.sparse_limit && !self.touched.contains(&at) {
            return Err(BudgetExceeded {
                resource: "buffer bytes",
                limit: self.initial.sparse_limit,
                location: format!("IR address {at:#x}"),
            }
            .into());
        }
        self.touched.insert(at);
        Ok(())
    }

    pub fn load(&mut self, address: u64, ty: Type) -> Result<Bits> {
        let mut result = Bits::default();
        for offset in 0..ty.bits() / 8 {
            let at = address
                .checked_add(u64::from(offset))
                .context("load wraps")?;
            let byte = if let Some(&b) = self.written.get(&at) {
                b
            } else if let Some(b) = self.initial.bytes.get(&at) {
                b.bits
            } else {
                let value = self
                    .initial
                    .pattern_byte(at)
                    .with_context(|| format!("missing snapshot byte {at:#x}"))?;
                self.touch(at)?;
                Bits {
                    value: value.into(),
                    known: 0xff,
                }
            };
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
            if let Some(byte) = self.initial.bytes.get(&at) {
                ensure!(byte.writable, "write to read-only byte {at:#x}");
            } else {
                ensure!(
                    self.initial.pattern_byte(at).is_some(),
                    "missing writable byte {at:#x}"
                );
            }
        }
        Ok(())
    }

    pub fn store(&mut self, address: u64, ty: Type, bits: Bits) -> Result<()> {
        self.require_writable(address, ty.bits() / 8)?;
        if !self.initial.patterns.is_empty() {
            for offset in 0..ty.bits() / 8 {
                let at = address + u64::from(offset);
                if !self.initial.bytes.contains_key(&at) {
                    self.touch(at)?;
                }
            }
        }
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
