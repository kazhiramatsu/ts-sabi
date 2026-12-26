//! Case-level timing diagnostics. Pair observations by case and iteration,
//! independent of which worker ran the check or in what order it completed.
use crate::Result;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};

const LIMIT: usize = 8;
const OUTCOMES: &[&str] = &[
    "outcome",
    "evidence",
    "proved",
    "refuted",
    "unknown",
    "ambiguous",
    "partial",
    "node_matches",
    "node_unsupported",
    "node_syntax_rejections",
    "node_differences",
];

struct Profile<'a> {
    name: &'a str,
    // Representative samples retain a consistent attribution of elapsed
    // time to phases, unlike summing independently selected percentiles.
    median: &'a Value,
    tail: &'a Value,
    iterations: usize,
}

impl Profile<'_> {
    fn times(row: &Value) -> Value {
        json!({
            "elapsed_us":row["elapsed_us"],
            "iteration":row["iteration"],
            "rust_typecheck_us":row["rust_typecheck_us"],
            "reference_typecheck_us":row["reference_typecheck_us"],
            "verify_us":row["verify_us"],
            "lean":row["lean"]
        })
    }

    fn json(&self) -> Value {
        json!({"case":self.name, "n":self.iterations,
            "p50_us":self.median["elapsed_us"],"p95_us":self.tail["elapsed_us"],
            "at_p95":Self::times(self.tail)})
    }
}

fn profiles(rows: &[Value]) -> Result<BTreeMap<&str, Profile<'_>>> {
    let mut samples = BTreeMap::<&str, Vec<&Value>>::new();
    for row in rows {
        let name = row["case"].as_str().ok_or("missing case id")?;
        row["elapsed_us"].as_u64().ok_or("invalid case timing")?;
        samples.entry(name).or_default().push(row);
    }
    Ok(samples
        .into_iter()
        .map(|(name, mut times)| {
            times.sort_by_key(|r| (r["elapsed_us"].as_u64(), r["iteration"].as_u64()));
            let n = times.len();
            let median = times[(n - 1) / 2];
            let tail = times[(95 * n).div_ceil(100) - 1];
            (
                name,
                Profile {
                    name,
                    median,
                    tail,
                    iterations: n,
                },
            )
        })
        .collect())
}

pub(super) fn slowest(rows: &[Value]) -> Result<Value> {
    let mut cases = profiles(rows)?.into_values().collect::<Vec<_>>();
    cases.sort_by_key(|c| std::cmp::Reverse(c.tail["elapsed_us"].as_u64()));
    Ok(Value::Array(
        cases.iter().take(LIMIT).map(Profile::json).collect(),
    ))
}

pub(super) fn slowest_files(rows: &[Value]) -> Value {
    let mut files = rows
        .iter()
        .filter(|r| r["verify_us"].is_u64())
        .collect::<Vec<_>>();
    files.sort_by_key(|r| std::cmp::Reverse(r["verify_us"].as_u64()));
    Value::Array(
        files
            .iter()
            .take(LIMIT)
            .map(|r| {
                json!({
                    "path":r["path"], "status":r["status"], "kind":r["kind"],
                    "verify_us":r["verify_us"], "read_us":r["read_us"], "lean":r["lean"]
                })
            })
            .collect(),
    )
}

fn index(report: &Value) -> Result<BTreeMap<(&str, u64), &Value>> {
    let rows = report["cases"]
        .as_array()
        .ok_or("missing cases in profile")?;
    let repeat = report["cohort"]["repeat"]
        .as_u64()
        .ok_or("missing repeat count")?;
    let files = report["cohort"]["inputs"]
        .as_object()
        .ok_or("missing input list")?;
    if repeat == 0 || repeat.checked_mul(files.len() as u64) != Some(rows.len() as u64) {
        return Err("incomplete baseline case timings".into());
    }
    let mut seen = BTreeMap::new();
    for row in rows {
        let name = row["case"].as_str().ok_or("missing case id")?;
        let iteration = row["iteration"].as_u64().ok_or("missing iteration")?;
        let input = files.get(name).ok_or("unexpected baseline case")?;
        if iteration == 0
            || iteration > repeat
            || row["input_hash"] != input[0]
            || row["suite"] != input[1]
            || !row["error"].is_null()
            || seen.insert((name, iteration), row).is_some()
        {
            return Err(format!("inconsistent baseline case {name} at repeat {iteration}").into());
        }
    }
    Ok(seen)
}

fn metric(before: &Value, after: &Value) -> Value {
    let percent = before
        .as_f64()
        .filter(|n| *n > 0.)
        .zip(after.as_f64())
        .map(|(old, new)| (new - old) * 100. / old);
    json!({"baseline":before,"current":after,"change_percent":percent})
}

pub(super) fn comparison(current: &Value, base: &Value, flags: &mut Vec<String>) -> Result<Value> {
    let mut changed = BTreeSet::new();
    let mut notes = BTreeSet::new();
    let old = index(base)?;
    for (key, row) in index(current)? {
        let original = old.get(&key).ok_or("unpaired baseline case")?;
        if OUTCOMES.iter().any(|k| row[*k] != original[*k]) {
            changed.insert(key.0);
        }
        if row["notes"] != original["notes"] {
            notes.insert(key.0);
        }
    }
    for name in &changed {
        flags.push(format!(
            "{name}: different verification outcome or evidence"
        ));
    }

    let previous = profiles(base["cases"].as_array().ok_or("missing baseline samples")?)?;
    let next = profiles(
        current["cases"]
            .as_array()
            .ok_or("missing current samples")?,
    )?;
    let mut deltas = Vec::new();
    for (name, p) in next {
        let old = previous.get(name).ok_or("incomplete baseline")?;
        let before = old.median["elapsed_us"]
            .as_u64()
            .ok_or("invalid baseline timing")?;
        let after = p.median["elapsed_us"]
            .as_u64()
            .ok_or("invalid sample timing")?;
        let diff = i64::try_from(i128::from(after) - i128::from(before))
            .map_err(|_| "invalid timing difference")?;
        if diff != 0 {
            deltas.push((diff,json!({"case":name,"delta_us":diff,
                "p50_us":metric(&old.median["elapsed_us"],&p.median["elapsed_us"]),
                "p95_us":metric(&old.tail["elapsed_us"],&p.tail["elapsed_us"]),
                "baseline_at_p50":Profile::times(old.median),"current_at_p50":Profile::times(p.median)
            })));
        }
    }
    deltas.sort_by_key(|d| d.0);
    let slower = deltas
        .iter()
        .rev()
        .take_while(|d| d.0 > 0)
        .take(LIMIT)
        .map(|d| &d.1)
        .collect::<Vec<_>>();
    let faster = deltas
        .iter()
        .take_while(|d| d.0 < 0)
        .take(LIMIT)
        .map(|d| &d.1)
        .collect::<Vec<_>>();
    let mut metrics = BTreeMap::new();
    for field in [
        "batch_us",
        "cold_build_us",
        "elapsed_us",
        "elapsed/p95_us",
        "batch_cases_per_minute",
        "checked_claims_per_minute",
        "cold_checked_claims_per_minute",
        "memory/child_rss_bytes",
        "rust_typecheck/p95_us",
        "reference_typecheck/p95_us",
        "verify/p95_us",
        "lean/search/p95_us",
        "lean/proof/p95_us",
        "lean/search/sum_us",
        "lean/proof/sum_us",
    ] {
        let path = format!("/performance/{field}");
        let before = base.pointer(&path).unwrap_or(&Value::Null);
        let after = current.pointer(&path).unwrap_or(&Value::Null);
        if before.is_number() || after.is_number() {
            metrics.insert(field, metric(before, after));
        }
    }
    Ok(json!({"metrics":metrics,"slower":slower,"faster":faster,
        "changed_outcomes":changed,"changed_notes":notes}))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn report() -> Value {
        let rows: Vec<_> = (1..=4)
            .map(|i| {
                json!({"case":"a","iteration":i,
            "input_hash":"abc","suite":"contract","elapsed_us":i*100,"proved":1,
            "evidence":"source","lean":{"proof_us":i*70},"notes":[]})
            })
            .collect();
        json!({"cohort":{"inputs":{"a":["abc","contract"]},"repeat":4},
            "performance":{"lean":{"proof":{"sum_us":700}}},"cases":rows})
    }

    #[test]
    fn timings_keep_the_costs_of_the_chosen_sample() -> Result<()> {
        let mut base = report();
        base["cases"].as_array_mut().unwrap().reverse();
        let worst = slowest(base["cases"].as_array().unwrap())?;
        assert_eq!(worst[0]["p50_us"], 200);
        assert_eq!(worst[0]["p95_us"], 400);
        assert_eq!(worst[0]["at_p95"]["lean"]["proof_us"], 280);
        let mut current = report();
        current["cases"][1]["elapsed_us"] = json!(250);
        current["performance"]["lean"]["proof"]["sum_us"] = json!(770);
        let mut flags = vec![];
        let diff = comparison(&current, &base, &mut flags)?;
        assert!(flags.is_empty());
        assert_eq!(diff["slower"][0]["delta_us"], 50);
        assert_eq!(diff["slower"][0]["p50_us"]["change_percent"], 25.);
        assert_eq!(diff["metrics"]["lean/proof/sum_us"]["change_percent"], 10.);
        Ok(())
    }

    #[test]
    fn profiles_require_the_same_work_and_evidence() -> Result<()> {
        let base = report();
        let mut other = base.clone();
        let mut flags = vec![];
        other["cases"][2]["evidence"] = json!("weaker");
        other["cases"][3]["notes"] = json!(["different witness"]);
        let diff = comparison(&other, &base, &mut flags)?;
        assert_eq!(diff["changed_outcomes"], json!(["a"]));
        assert_eq!(diff["changed_notes"], json!(["a"]));
        assert_eq!(flags.len(), 1);
        for (key, bad) in [
            ("iteration", json!(2)),
            ("case", json!("b")),
            ("input_hash", json!("def")),
            ("elapsed_us", json!(-1)),
        ] {
            let mut broken = base.clone();
            broken["cases"][0][key] = bad;
            assert!(comparison(&base, &broken, &mut vec![]).is_err());
        }
        Ok(())
    }
}
