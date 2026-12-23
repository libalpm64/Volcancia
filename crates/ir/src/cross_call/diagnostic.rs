//! Failed routes are diagnostics, never evidence of a value. Count the
//! first failing dependency per attempted route and retain one witness.
use super::*;

#[derive(Clone, Copy, Debug, Serialize)]
pub(super) struct Failure {
    pub reason: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    frame: Option<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    site: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    location: Option<Location>,
}

impl Failure {
    pub fn new(reason: &'static str) -> Self {
        Self {
            reason,
            frame: None,
            site: None,
            location: None,
        }
    }
    // A missing value produced *inside this callee path* cannot be
    // supplied by a different caller prefix. No inference across paths.
    pub fn prefix_independent(self) -> bool {
        self.frame == Some("callee")
            && matches!(
                self.reason,
                "frontier_result"
                    | "call_result"
                    | "frontier_memory"
                    | "call_memory"
                    | "undefined_value"
                    | "known_prefix"
                    | "memory_barrier"
                    | "missing_output"
            )
    }
    pub fn at(mut self, frame: u32, site: u32, location: Option<Location>) -> Self {
        self.frame = Some(match frame {
            0 => "caller",
            1 => "callee",
            _ => "preceding_call",
        });
        self.site = Some(site);
        self.location = location;
        self
    }
}

#[derive(Default, Debug)]
pub(super) struct Failures(BTreeMap<&'static str, (usize, Failure)>);

impl Failures {
    pub fn add(&mut self, failure: Failure) {
        self.0.entry(failure.reason).or_insert((0, failure)).0 += 1;
    }

    pub fn report(&self, attempts: usize) -> Json {
        let mut reasons: Vec<_> = self.0.values().collect();
        reasons.sort_by_key(|(count, _)| std::cmp::Reverse(*count));
        let examples: Vec<_> = reasons
            .iter()
            .map(|(count, cause)| {
                let mut row = json!(cause);
                row["count"] = json!(*count);
                row
            })
            .collect();
        json!({"attempts":attempts, "reasons":examples})
    }
}
