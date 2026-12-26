//! Keep a finding for every task, including correct helpers in a refuted
//! file. Only a certificate accepted by Lean can produce a report.
use super::{diagnostics, Program, Result};
use std::{fmt::Write, ops::Range, path::Path};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Status {
    Proved,
    Refuted,
    Unknown,
}

pub(super) fn initial(hints: &[String]) -> Vec<Status> {
    hints
        .iter()
        .map(|h| {
            if h == "ok" {
                Status::Proved
            } else {
                Status::Refuted
            }
        })
        .collect()
}

// Only after a counterexample has been found can the file be classified
// without a proof of every other task. Restrict retries to errors in the
// optional positive proofs. Each retry drops at least one such proof and
// the kernel checks the entire new certificate, including all witnesses.
pub(super) fn inconclusive(
    path: &Path,
    code: &str,
    optional: Range<usize>,
    error: &str,
    statuses: &mut [Status],
) -> bool {
    let failed = diagnostics::lines(path, error);
    let mut region = None;
    let mut changed = false;
    let offset = code[..optional.start].lines().count();
    for (j, line) in code[optional].lines().enumerate() {
        if line.starts_with("-- ") {
            region = line
                .strip_prefix("-- obligation ")
                .and_then(|n| n.parse::<usize>().ok());
        }
        if failed.contains(&(offset + j + 1)) {
            if let Some(i) = region {
                if statuses[i] == Status::Proved {
                    statuses[i] = Status::Unknown;
                    changed = true;
                }
            }
        }
    }
    changed
}

pub(super) fn emit(
    code: &mut String,
    program: &Program,
    audits: &mut Vec<String>,
    direct: &[usize],
    statuses: &[Status],
) -> Result<()> {
    // Auditing the verdict alone would miss successful translated
    // declarations that a failed file does not depend on.
    for (i, status) in statuses.iter().enumerate() {
        if *status == Status::Proved && !direct.contains(&i) {
            audits.push(format!("checked{i}"));
        }
    }
    if direct.is_empty() {
        return Ok(());
    }
    code.push_str("def findings : List Source.Finding := [\n");
    let mut laws = String::new();
    for &i in direct {
        let task = program.claims[i].1.task();
        let status = match statuses[i] {
            Status::Proved => {
                write!(
                    laws,
                    "⟨aligned{i}.mp (bridge{i}.mp checked{i}), range{i}⟩, "
                )?;
                "proved"
            }
            Status::Refuted => {
                write!(
                    laws,
                    "fun h => failed{i} (bridge{i}.mpr (aligned{i}.mpr h)), "
                )?;
                "refuted"
            }
            Status::Unknown => {
                laws.push_str("trivial, ");
                "unknown"
            }
        };
        writeln!(code, "  ⟨{task}, .{status}⟩,")?;
    }
    writeln!(
        code,
        "]
theorem findings_sound : Source.Findings sourceText declarations findings :=
  ⟨{laws}trivial⟩"
    )?;
    if direct.len() == statuses.len() {
        code.push_str(
            "theorem source_assessed : Source.Assessed sourceText findings :=
  ⟨declarations, canonical, by rw [pairing]; exact coverage, pairing, findings_sound⟩
theorem finding_for_declaration {d : Coverage.Decl} (hd : d ∈ declarations) :
    ∃ r ∈ findings, d.id ∈ Coverage.slots r.task ∧ Coverage.Linked declarations r.task ∧
      r.Sound sourceText declarations ∧
      ∀ other ∈ findings, d.id ∈ Coverage.slots other.task → other = r :=
  source_assessed.each canonical hd\n",
        );
        audits.extend([
            "source_assessed".to_owned(),
            "finding_for_declaration".to_owned(),
        ]);
        if !statuses.contains(&Status::Unknown) {
            code.push_str(
                "theorem source_decided :
    Source.ProgramCorrect sourceText ↔ ∀ r ∈ findings, r.status = .proved :=
  source_assessed.decided (by decide +kernel)\n",
            );
            audits.push("source_decided".to_owned());
        }
    } else {
        code.push_str(
            "theorem subset_assessed :
    Source.interpretedTasks sourceText = some (findings.map Source.Finding.task) ∧
    Source.Findings sourceText declarations findings := ⟨source_tasks, findings_sound⟩\n",
        );
        audits.push("subset_assessed".to_owned());
    }
    Ok(())
}

pub(super) fn summarize(
    program: &Program,
    statuses: &[Status],
    messages: &mut Vec<String>,
) -> usize {
    let mut unknown = 0;
    for ((name, _), status) in program.claims.iter().zip(statuses) {
        match status {
            Status::Proved => messages.push(format!("{name}: proved")),
            Status::Unknown => {
                messages.push(format!("{name}: unknown"));
                unknown += 1;
            }
            Status::Refuted => {}
        }
    }
    unknown
}

#[test]
fn retries_only_remove_positive_proofs_in_the_designated_region() {
    let path = Path::new("Certificate.lean");
    let fixed = "-- obligation 0\nmandatory\n-- end obligation\n";
    let trial =
        "-- obligation 0\nclaim\n-- end obligation\n-- obligation 1\nwitness\n-- end obligation\n";
    let code = format!("{fixed}{trial}footer\n");
    let limits = fixed.len()..fixed.len() + trial.len();
    let mut statuses = [Status::Proved, Status::Refuted];
    let ignored = "Certificate.lean:2:1: error\nCertificate.lean:8:1: error\nCertificate.lean:10:1: error\nOther.lean:5:1: error";
    assert!(!inconclusive(
        path,
        &code,
        limits.clone(),
        ignored,
        &mut statuses
    ));
    let inside = "Certificate.lean:5:1: error";
    assert!(inconclusive(
        path,
        &code,
        limits.clone(),
        inside,
        &mut statuses
    ));
    assert_eq!(statuses, [Status::Unknown, Status::Refuted]);
    assert!(!inconclusive(path, &code, limits, inside, &mut statuses));
}
