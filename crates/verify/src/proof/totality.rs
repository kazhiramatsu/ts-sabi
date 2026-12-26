//! Check _ensures on arbitrary output candidates, including wrong ones.
use super::{
    direct, input_condition,
    refutation::{concrete, fault_detail},
    specification, Obligation, Program, Result, Sort,
};
use std::fmt::Write;

pub(super) fn fault(code: &mut String, program: &Program, i: usize, keys: &str) -> Result<String> {
    if super::capacity::post_key(keys) {
        return super::capacity::post(code, program, i, keys, super::Goal::Total);
    }
    let Obligation::Function {
        contract,
        params,
        result,
        ..
    } = &program.claims[i].1
    else {
        return Err("a guard has no separate postcondition".into());
    };
    let raw = keys.split_whitespace().collect::<Vec<_>>();
    let [reason, inputs @ ..] = raw.as_slice() else {
        return Err("expected specification failure cause".into());
    };
    let detail = fault_detail(reason)?;
    let mut sorts = params.clone();
    sorts.push(*result);
    if inputs.len() != sorts.len() {
        return Err("invalid argument count for specification failure".into());
    }
    let mut arguments = String::new();
    let mut display = Vec::new();
    let mut data = Vec::new();
    for (&sort, key) in sorts.iter().zip(inputs) {
        let (v, js) = concrete(program, sort, key)?;
        write!(arguments, " {v}")?;
        data.push(format!("{} {v}", direct::box_value(sort)));
        display.push(js);
    }
    let domain = direct::concrete_inputs(&sorts);
    let data = data.join(", ");
    writeln!(
        code,
        "theorem partialPost{i} : Source.Scalar.PostFault sourceText declarations {contract}
    [{data}] .{reason} := by
  refine ⟨_, signature{i}.2, {domain}, ?_⟩
  apply Source.Scalar.post_failed (interpret{contract}{arguments})
  decide +kernel"
    )?;
    Ok(format!(
        "partial specification ({}), {detail}",
        display.join(", ")
    ))
}

pub(super) fn prove(code: &mut String, p: &Program, i: usize) -> Result<()> {
    let Obligation::Function {
        contract,
        params,
        result,
        ..
    } = &p.claims[i].1
    else {
        writeln!(
            code,
            "theorem total{i} : spec{i} := bridge{i}.mp checked{i}"
        )?;
        return Ok(());
    };
    let indexed = super::uses(p, *contract, "JSNumber.fromBig (Int.ofNat pos");
    let mut args = String::new();
    let mut binders = String::new();
    let mut split = String::new();
    for (j, &sort) in params.iter().chain([result]).enumerate() {
        write!(args, " x{j}")?;
        specification::bind(&mut binders, &mut split, p, &format!("x{j}"), sort)?;
        if indexed && matches!(sort, Sort::Array(_)) {
            writeln!(
                split,
                "  all_goals have bound_x{j} := Source.Scalar.Element.bounded _ _ valid_x{j}"
            )?;
        }
    }
    writeln!(
        code,
        "theorem total{i} : Source.Scalar.TotalPost sourceText declarations {contract} := by
  apply Source.Scalar.total_post signature{i}.2
  intro{binders}
  apply (Source.Scalar.answers_iff (interpret{contract}{args})).mpr"
    )?;
    if p.folds.contains_key(contract) {
        let mut evidence = String::new();
        for j in 0..params.len() {
            write!(evidence, " x{j}")?;
        }
        for (j, &sort) in params.iter().enumerate() {
            if input_condition(p, sort, "").is_some() {
                write!(evidence, " valid_x{j}")?;
            }
        }
        let candidate = params.len();
        writeln!(
            code,
            "  exact Outcome.Meets.post_ok (checked{i}{evidence}) x{candidate} (fun _ => rfl)"
        )?;
        return Ok(());
    }
    let simplify = if matches!(result, Sort::Array(_) | Sort::Record(_))
        || params.iter().all(|t| *t == Sort::Big) && *result == Sort::Big
    {
        "simp (config := {maxSteps := 40000})"
    } else {
        "simp_all (config := {contextual := true})"
    };
    let index_check = if indexed {
        "simp (disch := (try omega))"
    } else {
        "simp_all"
    };
    let fold =
        if super::uses(p, *contract, "Term.fold ") || super::uses(p, *contract, "Term.reduce") {
            "
    | (repeat' (apply Classical.or_iff_not_imp_left.mpr; intro blocked)
       repeat' apply And.intro
       all_goals first
         | (apply Outcome.fold_total; intros; simp <;> grind)
         | (apply Outcome.fold_positions; intros; simp <;> grind)
         | grind)"
        } else {
            ""
        };
    writeln!(
        code,
        "{split}  all_goals {simplify} <;> first{fold}
    | (apply Outcome.everyIndexed_if; intro condition i hi; {index_check} <;> grind)
    | (repeat' (apply Classical.or_iff_not_imp_left.mpr; intro blocked)
       apply Outcome.everyIndexed_ok
       intro i hi
       simp <;> grind)
    | grind
    | (repeat' (split <;> simp_all)) <;> grind"
    )?;
    Ok(())
}

pub(super) fn consequences(code: &mut String, audits: &mut Vec<String>) {
    code.push_str(
        "theorem source_callable {d : Coverage.Decl} (member : d ∈ declarations) :
    Source.DeclarationTotal sourceText declarations d :=
  source_total.each canonical member\n",
    );
    audits.push("source_callable".into());
}

pub(super) fn combined(code: &mut String, audits: &mut Vec<String>, all: bool) -> Result<()> {
    let (name, pair, proof) = if all {
        (
            "source_decision",
            "(pair : Coverage.Task.pair i j ∈ Source.tasks declarations)",
            "Source.exact_decision source_unique source_total canonical pair",
        )
    } else {
        (
            "source_pair_decision",
            "(one : (⟨.pair i j, .proved⟩ : Source.Finding) ∈ uniqueFindings)
    (safe : (⟨.pair i j, .proved⟩ : Source.Finding) ∈ totalFindings)",
            "unique_audit.decision total_audit canonical one safe",
        )
    };
    writeln!(
        code,
        "theorem {name} {{i j : Nat}} {{ps : List Source.Scalar.Kind}}
    {{k : Source.Scalar.Kind}} {{args : List Source.Scalar.Datum}}
    {pair}
    (sig : Source.Scalar.signatureOf sourceText declarations i = some (ps, k))
    (valid : Source.Scalar.Inputs ps args) :
    ∃ v, Source.Scalar.Inputs [k] [v] ∧ Source.Scalar.Returns sourceText declarations i j args v ∧
      ∀ w, Source.Scalar.Inputs [k] [w] → ∀ b,
        (Source.Scalar.invoke sourceText declarations j (args ++ [w]) = some (.ok (.bool b)) ↔
          (b = true ↔ v = w)) :=
  {proof} sig valid"
    )?;
    audits.push(name.into());
    Ok(())
}
