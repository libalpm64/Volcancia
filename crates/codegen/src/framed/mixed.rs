//! Bounds obligations discovered at a join of a stack address and
//! an external value. These never grant initialization or alias facts.
use super::*;

/// A rejected indexed read, available by downcasting the error from
/// RangeCompiler::compile_traced. The inferred index includes both
/// endpoints. The external requirement is measured from the base.
#[derive(Debug, Serialize)]
pub struct MixedRead {
    pub site: u32,
    pub stack_base: i32,
    pub index: Option<(u64, u64)>,
    pub scale: u8,
    pub displacement: i32,
    pub width: u16,
    /// Largest contiguous local region starting at this base, stopping
    /// before a saved register or the end of the allocation.
    local_bytes: u64,
    stack_range: Option<(i32, i32)>,
    external_bytes: Option<u64>,
}

impl MixedRead {
    pub(super) fn new(
        frame: &Frame,
        site: u32,
        stack_base: i32,
        index: Option<(u64, u64)>,
        scale: u8,
        displacement: i32,
        width: u16,
    ) -> Self {
        let mut lower = 0u32;
        let mut upper = frame.allocation;
        while lower < upper {
            let n = lower + (upper - lower).div_ceil(2);
            if i32::try_from(n)
                .ok()
                .and_then(|n| stack_base.checked_add(n))
                .is_some_and(|end| frame.owns_local(stack_base, end))
            {
                lower = n;
            } else {
                upper = n - 1;
            }
        }
        let footprint = || {
            let (min, max) = index?;
            if min > max || !matches!(scale, 1 | 2 | 4 | 8) || width == 0 {
                return None;
            }
            let offset = |x: u64| {
                x.checked_mul(u64::from(scale))?
                    .checked_add_signed(i64::from(displacement))
            };
            let start = offset(min)?;
            let end = offset(max)?.checked_add(u64::from(width))?;
            let local = |x: u64| stack_base.checked_add(i32::try_from(x).ok()?);
            let lo = local(start)?;
            let hi = local(end)?;
            // Keep the base, all intermediate offsets and the last byte
            // inside one allocation. Reject holes occupied by saved registers.
            frame.owns_local(stack_base, hi).then_some(((lo, hi), end))
        };
        let (stack_range, external_bytes) = footprint().unzip();
        Self {
            site,
            stack_base,
            index,
            scale,
            displacement,
            width,
            local_bytes: u64::from(lower),
            stack_range,
            external_bytes,
        }
    }

    /// Inclusive index limits needed for both alternatives. This is a
    /// required condition, even if the CFG supplied no usable index bound.
    /// It cannot establish object lifetime or whether a path obeys the guard.
    pub fn required_index(&self, readable_bytes: u64) -> Option<(u64, u64)> {
        if !matches!(self.scale, 1 | 2 | 4 | 8) || self.width == 0 {
            return None;
        }
        let scale = u64::from(self.scale);
        let last = self
            .local_bytes
            .min(readable_bytes)
            .checked_sub(u64::from(self.width))?;
        let bias = i64::from(self.displacement);
        let lo = u64::try_from((-bias).max(0)).ok()?.div_ceil(scale);
        let hi = last.checked_add_signed(-bias)? / scale;
        (lo <= hi).then_some((lo, hi))
    }

    /// Conditional bounds only. The caller must independently prove that
    /// every external alternative names at least this many live readable bytes.
    /// Returns the possible local read envelope relative to entry RSP.
    pub fn check_extent(&self, readable_bytes: u64) -> Option<std::ops::Range<i32>> {
        let (first, last) = self.required_index(readable_bytes)?;
        let (min, max) = self.index?;
        if min < first || max > last {
            return None;
        }
        let (lo, hi) = self.stack_range?;
        (readable_bytes >= self.external_bytes?).then_some(lo..hi)
    }
}

impl std::fmt::Display for MixedRead {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let reason = match (self.index, self.external_bytes) {
            (None, _) => "unknown index",
            (_, None) => "unproved local bounds",
            (_, Some(_)) => "external extent required",
        };
        write!(f, "mixed read ({reason}) at {:#x}", self.site)
    }
}
impl std::error::Error for MixedRead {}

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/framed_mixed.rs"]
mod tests;
