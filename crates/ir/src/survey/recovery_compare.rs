//! Match questions within the exact same images. A disappeared question
//! cannot count as progress. A changed expression needs review, not a verdict.
use super::*;

impl Grade {
    fn level(self) -> u8 {
        match self {
            Unavailable | Open => 0,
            Fragment => 1,
            Partial => 2,
            Answered => 3,
        }
    }
}

#[derive(Default, Serialize)]
struct Changes {
    matched: u64,
    improved: u64,
    regressed: u64,
    added: u64,
    removed: u64,
    changed_answers: u64,
    lost_answers: u64,
    gained_answers: u64,
    gained_bits: u64,
    lost_bits: u64,
    conflicting_bits: u64,
    gained_closures: u64,
    lost_closures: u64,
    newly_touched: u64,
    lost_touches: u64,
    previously_untracked: u64,
}

impl Changes {
    fn check(&mut self, before: Option<&Question>, after: Option<&Question>) -> bool {
        let Some(b) = before else {
            self.added += 1;
            return true;
        };
        let Some(a) = after else {
            self.removed += 1;
            return true;
        };
        self.matched += 1;
        let mut progressed = false;
        let mut lost = false;
        if let (Some(before), Some(after)) = (b.reach, a.reach) {
            self.gained_closures += u64::from(before != Reach::Closed && after == Reach::Closed);
            self.lost_closures += u64::from(before == Reach::Closed && after != Reach::Closed);
            self.newly_touched +=
                u64::from(before == Reach::Unexplained && after != Reach::Unexplained);
            self.lost_touches +=
                u64::from(before != Reach::Unexplained && after == Reach::Unexplained);
            progressed = after > before;
            lost = after < before;
        } else if b.reach.is_none() && a.reach.is_some() {
            self.previously_untracked += 1;
        } else if b.reach.is_some() && a.reach.is_none() {
            lost = true;
        }
        if lost || b.grade.level() > a.grade.level() {
            self.regressed += 1;
        } else if progressed || b.grade.level() < a.grade.level() {
            self.improved += 1;
        }
        let changed = b.answer.is_some() && a.answer.is_some() && b.answer != a.answer;
        self.changed_answers += u64::from(changed);
        self.lost_answers += u64::from(b.answer.is_some() && a.answer.is_none());
        self.gained_answers += u64::from(b.answer.is_none() && a.answer.is_some());
        let unknown = Fixed { mask: 0, value: 0 };
        let (x, y) = (b.fixed.unwrap_or(unknown), a.fixed.unwrap_or(unknown));
        let conflict = (x.value ^ y.value) & x.mask & y.mask;
        self.gained_bits += u64::from((y.mask & !x.mask).count_ones());
        self.lost_bits += u64::from((x.mask & !y.mask).count_ones());
        self.conflicting_bits += u64::from(conflict.count_ones());
        progressed
            || lost
            || b.grade != a.grade
            || b.answer != a.answer
            || b.reason != a.reason
            || b.blockers != a.blockers
            || x.mask != y.mask
            || conflict != 0
    }
}

// Follow the original reads even when a better expression exposes
// a different missing input. A smaller blocker count alone is ambiguous.
#[derive(Default, Serialize)]
struct BlockerChange {
    baseline: u64,
    retained: u64,
    answered: u64,
    partial: u64,
    other_blocked: u64,
    unavailable: u64,
    removed: u64,
    introduced: u64,
    other_reasons: Histogram,
}

fn track_blockers(
    totals: &mut BTreeMap<String, BlockerChange>,
    before: Option<&Question>,
    after: Option<&Question>,
) {
    for key in before.into_iter().flat_map(|q| &q.blockers) {
        let t = totals.entry(key.clone()).or_default();
        t.baseline += 1;
        let Some(q) = after else {
            t.removed += 1;
            continue;
        };
        match q.grade {
            Answered => t.answered += 1,
            Partial => t.partial += 1,
            Unavailable => t.unavailable += 1,
            _ if q.blockers.contains(key) => t.retained += 1,
            _ => {
                t.other_blocked += 1;
                for reason in &q.blockers {
                    *t.other_reasons.entry(reason.clone()).or_default() += 1;
                }
            }
        }
    }
    for key in after.into_iter().flat_map(|q| &q.blockers) {
        if before.is_none_or(|b| !b.blockers.contains(key)) {
            totals.entry(key.clone()).or_default().introduced += 1;
        }
    }
}

pub fn compare(before: &Scorecard, after: &Scorecard) -> Result<Json> {
    ensure!(
        [before, after]
            .iter()
            .all(|score| matches!(score.schema.as_str(), SCHEMA | "volcanca.recovery.x64.v1")),
        "incompatible recovery schema"
    );
    ensure!(
        !before.images.is_empty() && before.images.keys().eq(after.images.keys()),
        "different image sets or SHA-256 digests, cannot compare"
    );
    let mut total = Changes::default();
    let mut measures = BTreeMap::<&str, Changes>::new();
    let mut changes = Vec::new();
    let mut blockers = BTreeMap::new();
    let mut entry_changes = Vec::new();
    let mut removed_entries = 0usize;
    let mut added_entries = 0usize;
    for (digest, image) in &after.images {
        let old = &before.images[digest].entries;
        for at in old
            .keys()
            .chain(image.entries.keys())
            .collect::<BTreeSet<_>>()
        {
            let (left, right) = (old.get(at), image.entries.get(at));
            removed_entries += usize::from(right.is_none());
            added_entries += usize::from(left.is_none());
            if left.map(|e| (&e.totals.counts, e.limited))
                != right.map(|e| (&e.totals.counts, e.limited))
            {
                entry_changes.push(json!({"image":digest,"entry":at,
                    "before":left.map(|e| json!({"counts":e.totals.counts,"limited":e.limited})),
                    "after":right.map(|e| json!({"counts":e.totals.counts,"limited":e.limited}))}));
            }
            let keys = left
                .into_iter()
                .chain(right)
                .flat_map(|e| e.items.keys())
                .collect::<BTreeSet<_>>();
            for key in keys {
                let b = left.and_then(|e| e.items.get(key));
                let a = right.and_then(|e| e.items.get(key));
                let kind = key.split_once('/').context("invalid recovery key")?.0;
                measures.entry(kind).or_default().check(b, a);
                if kind == "caller_read" {
                    track_blockers(&mut blockers, b, a);
                }
                if total.check(b, a) {
                    changes.push(
                        json!({"image":digest,"entry":at,"question":key,"before":b,"after":a}),
                    );
                }
            }
        }
    }
    Ok(
        json!({"schema":"volcanica.recovery.diff.x64.v1","counts":total,
        "measures":measures,"read_blockers":blockers,"changes":changes,"entry_changes":entry_changes,
        "removed_entries":removed_entries,"added_entries":added_entries,
        "scope":"Same image digests and question keys. Added and removed questions have separate counts. Changed answers require review. Lost, gained and conflicting bits are counted on matched reads only."}),
    )
}
