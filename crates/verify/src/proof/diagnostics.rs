//! Map generated Lean failures back to the TypeScript obligations. The
//! certificate contains only numeric markers. All names stay in Rust.
use super::{Obligation, Program};
use std::collections::BTreeSet;
use std::path::Path;

fn location(program: &Program, line: &str) -> Option<String> {
    if let Some(id) = line.strip_prefix("-- declaration ") {
        return program.locations.get(&id.parse().ok()?).cloned();
    }
    let index = line.strip_prefix("-- obligation ")?.parse::<usize>().ok()?;
    let (_, task) = program.claims.get(index)?;
    match task {
        Obligation::Guard(id) => program.locations.get(id).cloned(),
        Obligation::Function {
            implementation,
            contract,
            ..
        } => Some(format!(
            "{} with {}",
            program.locations.get(implementation)?,
            program.locations.get(contract)?
        )),
    }
}

pub(super) fn lines(file: &Path, error: &str) -> BTreeSet<usize> {
    let prefix = format!("{}:", file.display());
    error
        .lines()
        .filter_map(|line| {
            let (n, _) = line.strip_prefix(&prefix)?.split_once(':')?;
            n.parse().ok()
        })
        .collect()
}

pub(super) fn explain(program: &Program, file: &Path, code: &str, error: &str) -> String {
    summarize(program, None, file, code, error)
}

pub(super) fn comparison(
    old: &Program,
    new: &Program,
    file: &Path,
    code: &str,
    error: &str,
) -> String {
    summarize(old, Some(new), file, code, error)
}

fn summarize(
    program: &Program,
    replacement: Option<&Program>,
    file: &Path,
    code: &str,
    error: &str,
) -> String {
    let lines = lines(file, error);
    if lines.is_empty() {
        return error.to_owned();
    }
    let mut region = None;
    let mut seen = BTreeSet::new();
    let mut summary = String::new();
    let mut second = false;
    for (i, line) in code.lines().enumerate() {
        match line {
            "namespace Replacement" => second = true,
            "end Replacement" => second = false,
            _ => {}
        }
        if line.starts_with("-- ") {
            let source = if second {
                replacement.unwrap_or(program)
            } else {
                program
            };
            region = location(source, line).map(|s| {
                if replacement.is_none() {
                    s
                } else if second {
                    format!("in replacement {s}")
                } else {
                    format!("in original {s}")
                }
            });
        }
        if lines.contains(&(i + 1)) {
            if let Some(source) = &region {
                if seen.insert(source.clone()) {
                    summary.push_str(&format!("unverified TypeScript declaration {source}\n"));
                }
            }
        }
    }
    for line in error.lines() {
        if super::audited_theorem(line).is_none() {
            summary.push_str(line);
            summary.push('\n');
        }
    }
    summary
}
