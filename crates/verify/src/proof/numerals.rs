//! Keep arithmetic on large bigint literals away from definitional
//! reduction of Nat.rec. The auxiliary lemma takes an arbitrary integer
//! and an equality to the exact magnitude read from the source. Only the
//! arithmetic solver needs the latter. The kernel checks both proofs.
use super::{Program, Result};
use std::fmt::Write;

pub(super) enum Goal {
    Meets(usize, usize),
    Range(usize),
    Step(usize, usize),
}

pub(super) fn abstract_large(code: &mut String, program: &Program, goal: Goal) -> Result<()> {
    use Goal::*;
    let (body, post) = match goal {
        Meets(i, j) | Step(i, j) => (i, j),
        Range(i) => (i, i),
    };
    if !matches!(goal, Step(..))
        && [body, post].iter().any(|id| {
            program.operational_loops.contains_key(id)
                || program.folds.contains_key(id)
                || program.recursive.contains(id)
        })
    {
        return Ok(());
    }
    let values = program
        .literals
        .iter()
        .filter(|(n, uses)| n.len() >= 4 && (uses.contains(&body) || uses.contains(&post)))
        .map(|(n, _)| n)
        .collect::<Vec<_>>();
    if values.is_empty() {
        return Ok(());
    }
    let (indent, names, location, extra) = match goal {
        Meets(i, j) => (
            "  ",
            format!("Outcome.meets_iff, Outcome.check, f{i}, src{i}, f{j}, src{j}"),
            "",
            "",
        ),
        Range(i) => ("  ", format!("f{i}, src{i}"), " at success ⊢", ""),
        Step(i, j) => (
            "    ",
            format!("step{i}, step{j}, srcStep{i}, srcStep{j}"),
            "",
            " [Outcome.Agree]",
        ),
    };
    writeln!(code, "{indent}all_goals try")?;
    writeln!(
        code,
        "{indent}  simp only [{names}, Source.bigLiteral]{location}"
    )?;
    for (j, n) in values.iter().enumerate() {
        writeln!(
            code,
            "{indent}  generalize large{j} : (Int.ofNat {n}) = bound{j}{location}"
        )?;
    }
    let contextual = if matches!(goal, Goal::Step(..)) {
        ""
    } else {
        " (config := {contextual := true})"
    };
    // Leave unresolved goals to the ordinary proof strategy. A failing
    // tactic inside as_aux_lemma would otherwise log a hard error even
    // under the outer try, losing valid numeric range proofs.
    writeln!(code, "{indent}  as_aux_lemma => simp{contextual}{extra} at * <;> try (first | grind | (repeat' (split <;> simp_all)) <;> grind)")?;
    Ok(())
}
