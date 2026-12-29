//! File-backed PE32+ views. No casts, loader calls, or assumptions about section names.
use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};

fn span(bytes: &[u8], offset: usize, size: usize) -> Result<&[u8]> {
    bytes
        .get(offset..)
        .and_then(|rest| rest.get(..size))
        .with_context(|| {
            format!("truncated PE data at file offset {offset:#x} (need {size} bytes)")
        })
}

// These helpers operate on already length-checked records.
pub(crate) fn word(b: &[u8]) -> u16 {
    u16::from_le_bytes([b[0], b[1]])
}

pub(crate) fn dword(b: &[u8]) -> u32 {
    u32::from_le_bytes([b[0], b[1], b[2], b[3]])
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Section {
    pub name: String,
    pub rva: u32,
    pub virtual_size: u32,
    pub file_offset: u32,
    pub file_size: u32,
    pub executable: bool,
}

impl Section {
    pub(crate) fn size(&self) -> u32 {
        if self.virtual_size == 0 {
            self.file_size
        } else {
            self.virtual_size
        }
    }

    pub fn contains(&self, rva: u32) -> bool {
        rva.checked_sub(self.rva)
            .is_some_and(|offset| offset < self.size())
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Headers {
    pub preferred_base: u64,
    pub image_size: u32,
    pub entry_rva: u32,
    pub subsystem: u16,
    pub dll: bool,
    pub sections: Vec<Section>,
}

impl Headers {
    pub fn section(&self, rva: u32) -> Option<&Section> {
        self.sections.iter().find(|s| s.contains(rva))
    }
}

pub(crate) struct Pe<'a> {
    pub(crate) file: &'a [u8],
    headers_size: u32,
    rx: std::collections::BTreeSet<u32>,
    readonly: std::collections::BTreeSet<u32>,
    writable: std::collections::BTreeSet<u32>,
    directories: &'a [u8],
    pub headers: Headers,
}

impl<'a> Pe<'a> {
    pub fn parse(file: &'a [u8]) -> Result<Self> {
        ensure!(
            !file.starts_with(b"version https://git-lfs.github.com/spec/"),
            "Git LFS pointer: the PE image bytes are missing"
        );
        let dos = span(file, 0, 64)?;
        ensure!(&dos[..2] == b"MZ", "missing MZ signature");
        let nt = dword(&dos[60..]) as usize;
        let coff = span(file, nt, 24)?;
        ensure!(&coff[..4] == b"PE\0\0", "missing PE signature");
        let machine = word(&coff[4..]);
        ensure!(
            machine == 0x8664,
            "unsupported PE machine {machine:#x}, expected AMD64"
        );
        let count = word(&coff[6..]) as usize;
        ensure!((1..=96).contains(&count), "invalid section count {count}");
        let opt_len = word(&coff[20..]) as usize;
        let opt = span(file, nt + 24, opt_len)?;
        ensure!(
            opt_len >= 112 && word(opt) == 0x20b,
            "expected PE32+ optional header"
        );
        let image_size = dword(&opt[56..]);
        let headers_size = dword(&opt[60..]);
        let table_at = nt + 24 + opt_len;
        let table = span(file, table_at, count * 40)?;
        ensure!(
            headers_size <= image_size
                && (headers_size as usize) <= file.len()
                && (headers_size as usize) >= table_at + table.len(),
            "invalid SizeOfHeaders"
        );
        let dir_count = dword(&opt[108..]) as usize;
        ensure!(
            dir_count <= (opt.len() - 112) / 8,
            "directories exceed optional header"
        );
        let directories = &opt[112..112 + dir_count * 8];

        let mut sections = Vec::with_capacity(count);
        let mut rx = std::collections::BTreeSet::new();
        let mut readonly = std::collections::BTreeSet::new();
        let mut writable = std::collections::BTreeSet::new();
        for record in table.as_chunks::<40>().0 {
            let name_len = record[..8].iter().position(|&b| b == 0).unwrap_or(8);
            let section = Section {
                name: String::from_utf8_lossy(&record[..name_len]).into_owned(),
                rva: dword(&record[12..]),
                virtual_size: dword(&record[8..]),
                file_size: dword(&record[16..]),
                file_offset: dword(&record[20..]),
                executable: dword(&record[36..]) & 0x2000_0000 != 0,
            };
            if section.file_size != 0 {
                ensure!(
                    section.file_offset >= headers_size,
                    "section overlaps file headers"
                );
                span(
                    file,
                    section.file_offset as usize,
                    section.file_size as usize,
                )?;
            }
            if dword(&record[36..]) & 0xe0000000 == 0x40000000 {
                readonly.insert(section.rva);
            }
            if dword(&record[36..]) & 0xe0000000 == 0x60000000 {
                rx.insert(section.rva);
            }
            if dword(&record[36..]) & 0x8000_0000 != 0 {
                writable.insert(section.rva);
            }
            sections.push(section);
        }
        sections.sort_by_key(|s| s.file_offset);
        let mut file_end = u64::from(headers_size);
        for s in sections.iter().filter(|s| s.file_size > 0) {
            ensure!(
                u64::from(s.file_offset) >= file_end,
                "overlapping section file data at {:#x}",
                s.file_offset
            );
            file_end = u64::from(s.file_offset) + u64::from(s.file_size);
        }
        sections.sort_by_key(|s| s.rva);
        let mut end = headers_size;
        for s in sections.iter().filter(|s| s.size() > 0) {
            ensure!(s.rva >= end, "overlapping virtual section at {:#x}", s.rva);
            end = s.rva.checked_add(s.size()).context("section RVA wraps")?;
            ensure!(end <= image_size, "section extends past SizeOfImage");
        }
        let headers = Headers {
            preferred_base: u64::from_le_bytes(opt[24..32].try_into().unwrap()),
            image_size,
            entry_rva: dword(&opt[16..]),
            subsystem: word(&opt[68..]),
            dll: word(&coff[22..]) & 0x2000 != 0,
            sections,
        };
        Ok(Self {
            file,
            headers_size,
            directories,
            rx,
            readonly,
            writable,
            headers,
        })
    }

    pub fn directory(&self, index: usize) -> Result<Option<(u32, u32)>> {
        let Some(entry) = self.directories.as_chunks::<8>().0.get(index) else {
            return Ok(None);
        };
        let (rva, size) = (dword(entry), dword(&entry[4..]));
        if rva == 0 && size == 0 {
            return Ok(None);
        }
        ensure!(
            rva != 0
                && size != 0
                && rva
                    .checked_add(size)
                    .is_some_and(|end| end <= self.headers.image_size),
            "invalid data directory {index} at {rva:#x}, size {size:#x}"
        );
        Ok(Some((rva, size)))
    }

    /// COFF FUNC definitions provide entry evidence for fixed-layout calls
    /// into the original image. Never infer a function from a nearby label.
    pub(crate) fn function_entries(&self) -> Option<std::collections::BTreeSet<u32>> {
        let nt = dword(&self.file[60..]) as usize;
        let coff = &self.file[nt..];
        let offset = dword(&coff[12..]) as usize;
        let count = dword(&coff[16..]) as usize;
        if offset == 0 || count > 4_000_000 {
            return None;
        }
        let table = self.file.get(offset..)?.get(..count * 18)?;
        let strings = self.file.get(offset + table.len()..)?;
        let strings = strings.get(..dword(strings.get(..4)?) as usize)?;
        let sections = &coff[24 + word(&coff[20..]) as usize..];
        let mut result = std::collections::BTreeSet::new();
        let mut i = 0;
        while i < count {
            let s = &table[i * 18..][..18];
            i += 1 + usize::from(s[17]);
            if i > count {
                return None;
            }
            if !matches!(s[16], 2 | 3) || word(&s[14..]) != 0x20 {
                continue;
            }
            let section = usize::from(word(&s[12..]));
            if section == 0 || section > self.headers.sections.len() {
                continue;
            }
            if dword(s) == 0 {
                let n = dword(&s[4..]) as usize;
                if n < 4 {
                    continue;
                }
                let name = strings.get(n..)?;
                if name.first() == Some(&0) || !name[..name.len().min(4096)].contains(&0) {
                    continue;
                }
            } else if s[0] == 0 {
                continue;
            }
            let base = dword(&sections[40 * (section - 1) + 12..]);
            let rva = base.checked_add(dword(&s[8..]))?;
            if self
                .headers
                .section(rva)
                .is_some_and(|s| s.rva == base && s.executable && rva - base < s.file_size)
            {
                result.insert(rva);
            }
        }
        Some(result)
    }

    /// Defined external function symbols only. Resolve section numbers against
    /// the original COFF section order, before sorting the PE view by RVA.
    pub(crate) fn personality_symbols(&self) -> Option<BTreeMap<u32, &'static str>> {
        let nt = dword(&self.file[60..]) as usize;
        let coff = &self.file[nt..];
        let offset = dword(&coff[12..]) as usize;
        let count = dword(&coff[16..]) as usize;
        let mut result = BTreeMap::new();
        if count == 0 {
            return Some(result);
        }
        if offset == 0 || count > 4_000_000 {
            return None;
        }
        let table = self.file.get(offset..)?.get(..count * 18)?;
        let strings = self.file.get(offset + table.len()..)?;
        let strings = strings.get(..dword(strings.get(..4)?) as usize)?;
        let sections = &coff[24 + word(&coff[20..]) as usize..];
        let mut i = 0;
        while i < count {
            let s = &table[i * 18..][..18];
            i += 1 + usize::from(s[17]);
            if i > count {
                return None;
            }
            if s[16] != 2 || word(&s[14..]) != 0x20 || dword(s) != 0 {
                continue;
            }
            let at = dword(&s[4..]) as usize;
            if at < 4 {
                continue;
            }
            let name = strings.get(at..)?;
            for symbol in ["rust_eh_personality", "__gxx_personality_seh0"] {
                if !name.starts_with(symbol.as_bytes()) || name.get(symbol.len()) != Some(&0) {
                    continue;
                }
                let section = usize::from(word(&s[12..]));
                if section == 0 || section > self.headers.sections.len() {
                    return None;
                }
                let base = dword(&sections[40 * (section - 1) + 12..]);
                let rva = base.checked_add(dword(&s[8..]))?;
                if self
                    .headers
                    .section(rva)
                    .is_none_or(|s| s.rva != base || !s.executable)
                {
                    return None;
                }
                if let Some(old) = result.insert(rva, symbol)
                    && old != symbol
                {
                    return None;
                }
            }
        }
        Some(result)
    }

    pub(crate) fn tail(&self, rva: u32) -> Result<&'a [u8]> {
        if rva < self.headers_size {
            return Ok(&self.file[rva as usize..self.headers_size as usize]);
        }
        let s = self
            .headers
            .section(rva)
            .with_context(|| format!("unmapped RVA {rva:#x}"))?;
        let offset = rva - s.rva;
        let backed = s.size().min(s.file_size);
        ensure!(offset < backed, "RVA {rva:#x} lies in zero-fill");
        let start = s.file_offset as usize;
        Ok(&self.file[start + offset as usize..start + backed as usize])
    }

    pub fn read(&self, rva: u32, size: usize) -> Result<&'a [u8]> {
        self.tail(rva)?.get(..size).with_context(|| {
            format!("range at RVA {rva:#x} of size {size:#x} exceeds file-backed data")
        })
    }

    pub(crate) fn rx_bytes(&self, lo: u32, hi: u32) -> Option<&'a [u8]> {
        self.rx
            .contains(&self.headers.section(lo)?.rva)
            .then(|| self.code(lo, hi).ok())?
    }

    pub(crate) fn section_writable(&self, rva: u32) -> bool {
        self.headers
            .section(rva)
            .is_some_and(|s| self.writable.contains(&s.rva))
    }

    pub(crate) fn readonly_data(&self, rva: u32, size: usize) -> Option<&'a [u8]> {
        self.readonly
            .contains(&self.headers.section(rva)?.rva)
            .then(|| self.read(rva, size).ok())?
    }

    /// PE32+ GuardCFDispatchFunctionPointer names a slot, not its contents.
    /// Never follow the pointer or infer a runtime destination from it.
    pub(crate) fn guard_dispatch_slot(&self) -> Option<u32> {
        self.guard_slot(120)
    }

    pub(crate) fn guard_check_slot(&self) -> Option<u32> {
        self.guard_slot(112)
    }

    pub(crate) fn xfg_dispatch_slot(&self) -> Option<u32> {
        self.guard_slot(288)
    }

    fn guard_slot(&self, offset: usize) -> Option<u32> {
        let (rva, size) = self.directory(10).ok()??;
        let required = u32::try_from(offset.checked_add(8)?).ok()?.max(148);
        if size < required {
            return None;
        }
        let config = self.readonly_data(rva, required as usize)?;
        if !(required..=size).contains(&dword(config)) || dword(&config[144..]) & 0x100 == 0 {
            return None;
        }
        let va = u64::from_le_bytes(config.get(offset..offset + 8)?.try_into().ok()?);
        let slot = u32::try_from(va.checked_sub(self.headers.preferred_base)?).ok()?;
        if slot == 0 || !slot.is_multiple_of(8) {
            return None;
        }
        self.readonly_data(slot, 8)?;
        Some(slot)
    }

    /// PE32+ GuardCFFunctionTable RVAs for declared indirect-call targets.
    pub(crate) fn guard_cf_functions(&self) -> Option<(BTreeSet<u32>, BTreeSet<u32>)> {
        let (rva, size) = self.directory(10).ok()??;
        if size < 148 {
            return None;
        }
        let config = self.readonly_data(rva, 148)?;
        let guard_flags = dword(&config[144..]);
        if !(148..=size).contains(&dword(config)) || guard_flags & 0x400 == 0 {
            return None;
        }
        let va = u64::from_le_bytes(config[128..136].try_into().ok()?);
        let count = usize::try_from(u64::from_le_bytes(config[136..144].try_into().ok()?)).ok()?;
        if count == 0 || count > 2_000_000 {
            return None;
        }
        let table_rva = u32::try_from(va.checked_sub(self.headers.preferred_base)?).ok()?;
        let stride = 4 + ((guard_flags >> 28) & 0xf) as usize;
        let bytes = self.readonly_data(table_rva, count.checked_mul(stride)?)?;
        let mut out = BTreeSet::new();
        // Keep the ordinary address-taken index even for unordered tables.
        // Only an unambiguous, unsuppressed XFG record can identify a
        // function with an eight-byte type identifier before its entry.
        let mut xfg = BTreeSet::new();
        let mut ordered = true;
        let mut previous = None;
        for chunk in bytes.chunks_exact(stride) {
            let target = dword(chunk);
            ordered &= previous.is_none_or(|p| p < target);
            previous = Some(target);
            out.insert(target);
            if guard_flags & 0x0080_0000 != 0 && chunk[4..] == [0x08] {
                xfg.insert(target);
            }
        }
        if !ordered {
            xfg.clear();
        }
        Some((out, xfg))
    }

    pub fn code(&self, begin: u32, end: u32) -> Result<&'a [u8]> {
        ensure!(
            begin < end && self.headers.section(begin).is_some_and(|s| s.executable),
            "invalid executable range {begin:#x}..{end:#x}"
        );
        self.read(begin, (end - begin) as usize)
    }

    fn import_name(&self, rva: u32) -> Result<&'a str> {
        ensure!(rva != 0, "null import name");
        let bytes = self.tail(rva)?;
        let end = bytes
            .iter()
            .take(4096)
            .position(|&b| b == 0)
            .context("unterminated or oversized import name")?;
        ensure!(
            end != 0
                && bytes[..end]
                    .iter()
                    .all(|b| b.is_ascii_graphic() || *b == b' '),
            "empty or non-printable import name"
        );
        Ok(std::str::from_utf8(&bytes[..end])?)
    }

    /// Delay-load metadata supplies slot boundaries only. Neither the on-disk
    /// helper address nor its eventual runtime replacement is a known target.
    pub(crate) fn delay_slots(&self) -> Result<BTreeSet<u32>> {
        let mut slots = BTreeSet::new();
        let Some((base, size)) = self.directory(13)? else {
            return Ok(slots);
        };
        ensure!(
            size.is_multiple_of(32) && size <= 65536 * 32,
            "invalid delay descriptor size"
        );
        let descriptors = self
            .readonly_data(base, size as usize)
            .context("invalid delay descriptors")?;
        for d in descriptors.as_chunks::<32>().0 {
            if d.iter().all(|&x| x == 0) {
                return Ok(slots);
            }
            ensure!(dword(d) == 1, "unsupported delay descriptor attributes");
            self.import_name(dword(&d[4..]))?;
            let mut slot = dword(&d[12..]);
            let mut lookup = dword(&d[16..]);
            ensure!(
                slot != 0
                    && lookup != 0
                    && slot != lookup
                    && slot.is_multiple_of(8)
                    && lookup.is_multiple_of(8),
                "invalid delay tables"
            );
            loop {
                let entry = self
                    .readonly_data(lookup, 8)
                    .context("invalid delay name table")?;
                let raw = u64::from_le_bytes(entry.try_into()?);
                ensure!(
                    self.headers.section(slot).is_some_and(|s| !s.executable),
                    "executable delay table"
                );
                let data = self.read(slot, 8)?;
                if raw == 0 {
                    ensure!(data == [0; 8], "missing delay IAT terminator");
                    break;
                }
                if raw >> 63 != 0 {
                    ensure!(raw & 0x7fff_ffff_ffff_0000 == 0, "invalid delay ordinal");
                } else {
                    ensure!(raw <= 0x7fff_ffff, "invalid delay name RVA");
                    self.read(raw as u32, 2)?;
                    self.import_name(raw as u32 + 2)?;
                }
                ensure!(
                    slots.len() < 250_000 && slots.insert(slot),
                    "duplicate or excessive delay slots"
                );
                slot = slot.checked_add(8).context("delay slot overflow")?;
                lookup = lookup.checked_add(8).context("delay lookup overflow")?;
            }
        }
        anyhow::bail!("unterminated delay descriptor table")
    }

    /// Ordinary PE imports indexed by the address of each slot, never by its runtime contents.
    pub fn imports(&self) -> Result<BTreeMap<u32, String>> {
        let mut result = BTreeMap::new();
        let Some((base, size)) = self.directory(1)? else {
            return Ok(result);
        };
        let mut budget = 16 * 1024 * 1024usize;
        for descriptor in self
            .read(base, size as usize)?
            .as_chunks::<20>()
            .0
            .iter()
            .take(65536)
        {
            if descriptor.iter().all(|&b| b == 0) {
                return Ok(result);
            }
            let dll = self.import_name(dword(&descriptor[12..]))?;
            let iat = dword(&descriptor[16..]);
            ensure!(iat != 0, "null import address table");
            let lookup = match dword(descriptor) {
                0 => iat,
                rva => rva,
            };
            let mut thunks = self.tail(lookup)?.as_chunks::<8>().0.iter();
            let mut slot = iat;
            loop {
                let raw = u64::from_le_bytes(*thunks.next().context("unterminated import table")?);
                if raw == 0 {
                    break;
                }
                ensure!(
                    result.len() < 250_000,
                    "import count exceeds analysis limit"
                );
                self.read(slot, 8)?;
                let name = if raw >> 63 != 0 {
                    ensure!(raw & 0x7fff_ffff_ffff_0000 == 0, "invalid import ordinal");
                    format!("#{}", raw as u16)
                } else {
                    ensure!(
                        raw <= 0x7fff_ffff,
                        "unsupported bound import without name table"
                    );
                    self.read(raw as u32, 2)?;
                    self.import_name(raw as u32 + 2)?.to_owned()
                };
                budget = budget
                    .checked_sub(dll.len() + name.len() + 1)
                    .context("import names exceed analysis limit")?;
                ensure!(
                    result.insert(slot, format!("{dll}!{name}")).is_none(),
                    "duplicate import slot {slot:#x}"
                );
                slot = slot.checked_add(8).context("import slot overflow")?;
            }
        }
        anyhow::bail!("unterminated or oversized import descriptor table")
    }

    /// Names for local code only. Preserve aliases but never treat forwarded exports as code.
    pub fn exports(&self) -> Result<BTreeMap<u32, Vec<String>>> {
        let mut result = BTreeMap::<u32, Vec<String>>::new();
        let Some((base, size)) = self.directory(0)? else {
            return Ok(result);
        };
        ensure!(size >= 40, "truncated export directory");
        let dir = self.read(base, 40)?;
        let functions = dword(&dir[20..]) as usize;
        let count = dword(&dir[24..]) as usize;
        if count == 0 {
            return Ok(result);
        }
        ensure!(
            functions <= 1_000_000 && count <= 1_000_000,
            "export table exceeds analysis limit"
        );
        let addresses = self.read(dword(&dir[28..]), functions * 4)?;
        let names = self.read(dword(&dir[32..]), count * 4)?;
        let ordinals = self.read(dword(&dir[36..]), count * 2)?;
        let mut budget = 16 * 1024 * 1024usize;
        for (name, index) in names
            .as_chunks::<4>()
            .0
            .iter()
            .zip(ordinals.as_chunks::<2>().0)
        {
            let ordinal = word(index) as usize;
            ensure!(ordinal < functions, "export ordinal {ordinal} out of range");
            let rva = dword(&addresses[ordinal * 4..]);
            if (base..base + size).contains(&rva)
                || !self.headers.section(rva).is_some_and(|s| s.executable)
            {
                continue;
            }
            let bytes = self.tail(dword(name))?;
            let len = bytes
                .iter()
                .take(4096)
                .position(|&b| b == 0)
                .context("unterminated or oversized export name")?;
            budget = budget
                .checked_sub(len + 1)
                .context("export names exceed analysis limit")?;
            let name = std::str::from_utf8(&bytes[..len]).context("invalid export name")?;
            ensure!(
                !name.is_empty() && name.bytes().all(|b| b.is_ascii_graphic() || b == b' '),
                "non-printable export name"
            );
            result.entry(rva).or_default().push(name.to_owned());
        }
        Ok(result)
    }
}
