//! Compare postconditions on the entire input and result domains. The
//! replacement may have new helpers, all checked before this comparison.
mod boundary;
use super::{scalars, search, specification, Obligation, Pair, Result};
use crate::proof::{
    arguments::{Argument, Arguments},
    refutation::{concrete, fault_detail},
    Sort,
};
use std::fmt::Write;

pub(super) const REFINES: &str = "Source.Refines Replacement.sourceText Original.sourceText";

pub(super) fn search(code: &mut String, pair: &Pair<'_>, i: usize, j: usize) -> Result<()> {
    let new = pair.new.program;
    let (
        Obligation::Function { contract: a, .. },
        Obligation::Function {
            params,
            result,
            contract: b,
            ..
        },
    ) = (&pair.old.program.claims[i].1, &new.claims[j].1)
    else {
        return Err("expected two postconditions".into());
    };
    let mut domains = Vec::new();
    let mut args = String::new();
    for (k, &sort) in params.iter().enumerate() {
        let (keys, value) = domain(
            code,
            new,
            sort,
            &format!("Gap{i}_{k}"),
            &format!("xs[{k}]!"),
        )?;
        domains.push(keys);
        write!(args, " {value}")?;
    }
    let (outputs, value) = domain(code, new, *result, &format!("Gap{i}_out"), "candidate")?;
    let keys = domains.join(", ");
    writeln!(code, "#eval probeRefinement {i} [{keys}] {outputs} (fun xs candidate => Original.src{a}{args} {value}) (fun xs candidate => Replacement.src{b}{args} {value})")?;
    boundary::search(code, pair, i, j)
}

fn domain(
    code: &mut String,
    new: &crate::program::Program,
    sort: Sort,
    name: &str,
    key: &str,
) -> Result<(String, String)> {
    let (keys, value) = search::domain(code, new, sort, name, key, false)?;
    let keys = match sort {
        Sort::Big => "(Replacement.probes ++ Original.probes).eraseDups".to_owned(),
        Sort::Text => "((List.range samples.length).map Int.ofNat)".to_owned(),
        _ => keys,
    };
    Ok((keys, value))
}

pub(super) fn witness(
    code: &mut String,
    audits: &mut Vec<String>,
    pair: &Pair<'_>,
    i: usize,
    j: usize,
    hint: &str,
) -> Result<String> {
    let (name, old) = &pair.old.program.claims[i];
    let new = pair.new.program;
    let (
        Obligation::Function {
            implementation: left,
            contract: a,
            ..
        },
        Obligation::Function {
            implementation: right,
            contract: b,
            params,
            result,
        },
    ) = (old, &new.claims[j].1)
    else {
        return Err("expected two postconditions".into());
    };
    if let Some((tag, reason)) = hint.split_once(' ') {
        if crate::proof::capacity::post_key(tag) {
            return boundary::witness(code, audits, pair, i, j, tag, reason);
        }
    }
    let tokens = hint.split_whitespace().collect::<Vec<_>>();
    let [reason, keys @ .., output] = tokens.as_slice() else {
        return Err("missing refinement witness".into());
    };
    let (why, detail) = match *reason {
        "no" => (".no".to_owned(), "false"),
        fault => (format!("(.fault .{fault})"), fault_detail(fault)?),
    };
    let row = Arguments::concrete(new, params, keys)?;
    let value = Argument::concrete(*result, concrete(new, *result, output)?);
    let inputs = row.data();
    let candidate = value.boxed();
    let typed = value.domain();
    let valid = row.proof();
    let args = row.args();
    let term = &value.term;
    let n = scalars(name);
    writeln!(code, "theorem contract_difference : ContractGap beforeFile afterFile {left} {a} {right} {b} [{inputs}] ({candidate}) {why} := by
  refine contract_gap (a := beforeFile) (b := afterFile)
    Original.signature{i}.1 Replacement.signature{j}.1 ({valid}) ({typed} .nil)
    (Original.interpret{a}{args} {term}) (Replacement.interpret{b}{args} {term}) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem lost_client_property : ∃ r,
    Source.Client.Ensures beforeFile r (observeCall {n:?} [{inputs}]) (fun _ y => y ≠ {candidate}) ∧
    ¬ Source.Client.Ensures afterFile r (observeCall {n:?} [{inputs}]) (fun _ y => y ≠ {candidate}) := by
  obtain ⟨r, _, _, oldProof, lost, _⟩ :=
    contract_difference.client (n := {n:?}) before_verified after_verified
      (by decide +kernel) (by decide +kernel)
  exact ⟨r, oldProof, lost⟩")?;
    audits.extend(["contract_difference", "lost_client_property"].map(str::to_owned));
    Ok(format!(
        "new specification accepts {} for ({}), original: {detail}",
        value.shown,
        row.display()
    ))
}

pub(super) fn prove(code: &mut String, pair: &Pair<'_>, i: usize, j: usize) -> Result<()> {
    let old = &pair.old.program.claims[i].1;
    let new = &pair.new.program.claims[j].1;
    writeln!(
        code,
        "-- obligation {i}
section
attribute [local simp] JSNumber.same
theorem retain{i} : Retains beforeFile afterFile ({}) ({}) := by",
        old.task(),
        new.task()
    )?;
    match (old, new) {
        (Obligation::Guard(_), Obligation::Guard(_)) => {
            writeln!(code, "  exact (guards (a := beforeFile) (b := afterFile) Original.read_guard{i} Replacement.read_guard{j}).mpr (by decide +kernel)")?;
        }
        (
            Obligation::Function { contract: a, .. },
            Obligation::Function {
                params,
                result,
                contract: b,
                ..
            },
        ) => {
            let mut args = String::new();
            let mut binders = String::new();
            let mut split = String::new();
            let mut cases = String::new();
            for (k, &sort) in params.iter().chain([result]).enumerate() {
                let arg = format!("x{k}");
                write!(args, " {arg}")?;
                specification::bind(&mut binders, &mut split, pair.new.program, &arg, sort)?;
                if matches!(
                    sort,
                    Sort::Text | Sort::Bool | Sort::Array(_) | Sort::Number
                ) {
                    write!(cases, " | cases {arg} <;> simp_all <;> grind")?;
                }
            }
            // Unifying two otherwise identical terms can unfold both
            // complete source texts through the literal witnesses. Rewrite
            // the checked literals before trying definitional equality.
            writeln!(
                code,
                "  refine retains_functions (a := beforeFile) (b := afterFile) Original.signature{i}.1 Replacement.signature{j}.1 ?_
  intro{binders}
  refine of_postconditions (a := beforeFile) (b := afterFile) (Original.interpret{a}{args}) (Replacement.interpret{b}{args}) ?_
  intro accepted
  try (simp at accepted ⊢ <;> exact accepted)"
            )?;
            code.push_str(&split);
            // After case analysis the two schema-specific accessors can
            // reduce to the same field by definitional equality. They may
            // have different generated names in the two namespaces.
            let record_case = if params
                .iter()
                .chain([result])
                .any(|x| matches!(x, Sort::Record(_)))
            {
                "\n    | simp_all (config := {contextual := true}) <;> (repeat' apply And.intro) <;> first | rfl' | grind"
            } else {
                ""
            };
            writeln!(
                code,
                "  all_goals first{record_case}
    | simp_all (config := {{contextual := true}}) <;> first
      | grind
      | (try replace accepted := of_decide_eq_true accepted) <;> subst_vars <;> decide +kernel
    | simp at accepted ⊢ <;> first | grind{cases}
    | grind"
            )?;
        }
        _ => return Err("incompatible function kinds".into()),
    }
    code.push_str("end\n-- end obligation\n");
    Ok(())
}

pub(super) fn conclude(code: &mut String, audits: &mut Vec<String>, laws: &str) -> Result<()> {
    writeln!(
        code, "theorem links_cover : CoversOld beforeFile afterFile links := by decide +kernel
theorem source_refines : {REFINES} :=
  (refines_iff before_verified after_verified links_cover).mpr ⟨{laws}trivial⟩
theorem source_trace_subset {{r : Source.Scalar.Kind}} {{c : Source.Client}}
    (typed : Source.Client.Typed beforeFile r c) :
    Source.Client.Typed afterFile r c ∧
      ∀ vs x, Source.Client.Trace afterFile c vs x → Source.Client.Trace beforeFile c vs x :=
  Source.Refines.client (a := beforeFile) (b := afterFile)
    source_refines before_verified.2 after_verified.2 typed
theorem source_reuses_proofs {{r : Source.Scalar.Kind}} {{c : Source.Client}} {{goal : Source.Client.Property}}
    (proof : Source.Client.Ensures beforeFile r c goal) :
    Source.Client.Ensures afterFile r c goal :=
  Source.Refines.ensures (a := beforeFile) (b := afterFile)
    source_refines before_verified.2 after_verified.2 proof
theorem source_refined_results (unique : Source.UniquelySpecified Original.sourceText) :
    Includes beforeFile afterFile :=
  Source.Refines.includes (a := beforeFile) (b := afterFile)
    source_refines before_verified.2 after_verified.2 unique"
    )?;
    audits.extend(
        [
            "links_cover",
            "source_refines",
            "source_trace_subset",
            "source_reuses_proofs",
            "source_refined_results",
        ]
        .map(str::to_owned),
    );
    Ok(())
}
