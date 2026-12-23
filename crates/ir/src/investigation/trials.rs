//! Scoped checks of predicted console behavior. A match binds one image,
//! one declared experiment and its input. Never use it as a register value,
//! unconditional summary or evidence for an unobserved path.
use crate::sha256;
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Report {
    schema: String,
    trials: Vec<Outcome>,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Outcome {
    name: String,
    family: String,
    sha256: String,
    id: String,
    stdin_sha256: String,
    exit_code: u32,
    stdout_bytes: usize,
    stdout_sha256: String,
    stderr_empty: bool,
}

#[derive(Serialize)]
pub struct Check {
    pub matched: bool,
    pub expected_sha256: String,
    pub outcome: Outcome,
    pub failures: Vec<&'static str>,
}

pub struct Book {
    pub evidence_sha256: String,
    rows: BTreeMap<(String, String), Outcome>,
}

fn digest(s: &str) -> bool {
    s.len() == 64
        && s.bytes()
            .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
}

impl Book {
    pub fn read(bytes: &[u8]) -> Result<Self> {
        ensure!(bytes.len() <= 16 * 1024 * 1024, "oversized trial file");
        let report: Report = serde_json::from_slice(bytes)?;
        ensure!(
            matches!(
                report.schema.as_str(),
                "volcanica.lpac.trials.v1" | "volcanca.lpac.trials.v1"
            ) && !report.trials.is_empty(),
            "invalid trial report"
        );
        let mut rows = BTreeMap::new();
        for item in report.trials {
            ensure!(
                !item.id.is_empty()
                    && digest(&item.sha256)
                    && digest(&item.stdin_sha256)
                    && digest(&item.stdout_sha256)
                    && item.stdout_bytes <= 65536,
                "invalid trial fields"
            );
            let key = (item.sha256.clone(), item.id.clone());
            ensure!(rows.insert(key, item).is_none(), "duplicate trial");
        }
        Ok(Self {
            evidence_sha256: sha256(bytes),
            rows,
        })
    }

    /// The local test runner records SHA-256 after normalizing CRLF on stdout.
    /// An identity error invalidates the import. A differing answer is retained
    /// as contrary evidence so a caller can report the affected experiment.
    pub fn check(
        &mut self,
        name: &str,
        family: &str,
        image_sha256: &str,
        id: &str,
        input: &[u8],
        expected: &str,
    ) -> Result<Check> {
        let key = (image_sha256.to_owned(), id.to_owned());
        let row = self
            .rows
            .get(&key)
            .with_context(|| format!("missing trial {name}/{id}"))?;
        ensure!(
            row.name == name && row.family == family && row.stdin_sha256 == sha256(input),
            "trial identity or input mismatch for {name}/{id}"
        );
        let normal = expected.replace("\r\n", "\n");
        let expected_sha256 = sha256(normal.as_bytes());
        let mut failures = vec![];
        if row.exit_code != 0 {
            failures.push("exit_code");
        }
        if !row.stderr_empty {
            failures.push("stderr");
        }
        if expected_sha256 != row.stdout_sha256 {
            failures.push("stdout");
        }
        if !(normal.len()..=normal.len() + normal.matches('\n').count()).contains(&row.stdout_bytes)
        {
            failures.push("stdout_length");
        }
        Ok(Check {
            matched: failures.is_empty(),
            expected_sha256,
            outcome: self.rows.remove(&key).unwrap(),
            failures,
        })
    }

    pub fn finish(self) -> Result<()> {
        ensure!(self.rows.is_empty(), "unrequested trial in evidence");
        Ok(())
    }
}

#[cfg(test)]
#[path = "../../../../tests/unit/ir/investigation_trials.rs"]
mod tests;
