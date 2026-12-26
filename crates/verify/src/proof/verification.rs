//! Synthesize the proof for each unrefuted contract. A failed file may
//! still contain correct functions, including ones called by a faulty body.
use super::numerals::{abstract_large, Goal};
use super::{
    classification::Status, fold, input_condition, typing, Obligation, Program, Result, Sort,
};
use std::fmt::Write;

// A guard on two input lengths can justify cross-indexing. Keep the
// unsplit version for proofs that do not require this case distinction.
fn indexed(code: &mut String, params: &[Sort], simplify: &str) -> Result<()> {
    let arrays = params
        .iter()
        .enumerate()
        .filter_map(|(j, t)| matches!(t, Sort::Array(_)).then_some(j))
        .collect::<Vec<_>>();
    writeln!(code, "    | {simplify}")?;
    if let [left, right] = arrays.as_slice() {
        writeln!(
            code,
            "    | by_cases len : x{left}.length = x{right}.length <;> {simplify}"
        )?;
    }
    Ok(())
}

// Simplify a mapped value at an in-range position before expanding zipIdx.
fn indexed_map(code: &mut String, params: &[Sort]) -> Result<()> {
    indexed(code, params,
        "simp (config := {contextual := true}) (disch := (first | omega | intros; simp (disch := (try omega)) <;> try omega | fail))
        [-Outcome.mapIndexed_value, Outcome.meets_iff, Outcome.check, *] <;>
      (repeat' apply And.intro) <;> first | (apply Outcome.everyIndexed_ok; intros; simp; grind) | grind")
}

fn indexed_reduce(code: &mut String, params: &[Sort]) -> Result<()> {
    indexed(
        code,
        params,
        "simp [Outcome.meets_iff, Outcome.check, *] <;>
      (repeat' apply And.intro) <;> first
        | (apply Outcome.fold_positions; intros; simp <;> grind)
        | (apply Outcome.fold_positions_value; intros; simp <;> grind)
        | (apply Outcome.count_values; intros; simp <;> grind)
        | (apply Outcome.all_values; intros; simp <;> grind)
        | (apply Outcome.any_values; intros; simp <;> grind)
        | (apply Outcome.mismatch_values; intros; simp <;> grind)
        | (apply Outcome.never_values; intros; simp <;> grind)
        | grind",
    )
}

fn reduce(code: &mut String, params: &[Sort], reads_element: bool) -> Result<()> {
    let solve = "(repeat' apply And.intro) <;> first
        | (apply Outcome.fold_total; intros; simp <;> grind)
        | (apply Outcome.fold_values; intros; simp <;> grind)
        | (apply Outcome.fold_project <;> intros <;> simp <;> grind)
        | (apply Outcome.count_values; intros; simp <;> grind)
        | (apply Outcome.all_values; intros; simp <;> grind)
        | (apply Outcome.any_values; intros; simp <;> grind)
        | (apply Outcome.mismatch_values; intros; simp <;> grind)
        | (apply Outcome.never_values; intros; simp <;> grind)
        | (symm; apply Outcome.count_values; intros; simp <;> grind)
        | (symm; apply Outcome.all_values; intros; simp <;> grind)
        | (symm; apply Outcome.any_values; intros; simp <;> grind)
        | (apply Outcome.fold_on; intros; simp <;> grind)
        | grind";
    writeln!(
        code,
        "    | simp [Outcome.meets_iff, Outcome.check, *] <;> {solve}"
    )?;
    if reads_element {
        // The body never executes on an empty array. On nonempty arrays
        // keep the whole list symbolic for the induction on its elements.
        let nested = solve.replace('\n', "\n    ");
        for (j, sort) in params.iter().enumerate() {
            if matches!(sort, Sort::Array(_)) {
                writeln!(
                    code,
                    "    | by_cases empty : x{j} = []
      · simp [Outcome.meets_iff, Outcome.check, empty]
      · have hn : 0 < x{j}.length := by cases x{j} <;> simp_all
        have nz := Nat.ne_of_lt hn
        simp [Outcome.meets_iff, Outcome.check, *] <;> {nested}"
                )?;
            }
        }
    }
    Ok(())
}

pub(super) fn emit(
    code: &mut String,
    program: &Program,
    interpreted: &[usize],
    statuses: &[Status],
) -> Result<()> {
    // In an acyclic graph, a callee has strictly fewer transitive
    // dependencies. Clients may use the checked induction theorems
    // without unfolding a recursive call or a loop.
    let mut order: Vec<_> = program.claims.iter().enumerate().collect();
    order.sort_by_key(|(_, (_, c))| match c {
        Obligation::Guard(_) => 0,
        Obligation::Function { implementation, .. } => program.callees[implementation].len(),
    });
    for (i, (_, claim)) in order {
        if statuses[i] != Status::Proved {
            continue;
        }
        writeln!(code, "-- obligation {i}")?;
        // Expose zipped pairs for a Boolean search, but keep the
        // position-wise view for contracts checking an output array.
        let local_rules = match claim {
            Obligation::Function { implementation, .. } => {
                if (super::uses(program, *implementation, "Term.reduce")
                    || super::uses(program, *implementation, "Term.fold "))
                    && !program.folds.contains_key(implementation)
                {
                    if super::uses(program, *implementation, "Term.reduceIndexed") {
                        Some("Outcome.fold_map Outcome.fold_filter Outcome.all_positions")
                    } else {
                        Some("Outcome.fold_map Outcome.fold_filter")
                    }
                } else if super::uses(program, *implementation, "Term.someIndexed") {
                    Some("Outcome.symmetric_beq Outcome.all_positions List.any_eq_not_all_not")
                } else if [
                    "Term.filterIndexed",
                    "Term.findIndexed",
                    "Term.findIndexWithIndex",
                ]
                .iter()
                .any(|method| super::uses(program, *implementation, method))
                {
                    Some("Outcome.symmetric_beq")
                } else {
                    None
                }
            }
            _ => None,
        };
        let mut local_rules = local_rules.unwrap_or_default().to_string();
        if let Obligation::Function {
            contract,
            implementation,
            ..
        } = claim
        {
            if super::uses(program, *implementation, "WhileLoop.finish")
                || super::uses(program, *contract, "WhileLoop.finish")
            {
                local_rules.push_str(" Outcome.accumulates_all Outcome.accumulates_any");
            }
            if !program.folds.contains_key(implementation) && program.folds.contains_key(contract) {
                write!(local_rules, " f{contract} Outcome.start")?;
            }
        }
        if !local_rules.is_empty() {
            writeln!(code, "section\nattribute [local simp] {local_rules}")?;
        }
        let fold = fold::Fold::from(program, claim);
        if let Some(fold) = &fold {
            fold.header(code, i)?;
        } else {
            writeln!(code, "theorem checked{i} : claim{i} := by")?;
        }
        let mut same_inputs = Vec::new();
        if let Obligation::Function {
            implementation: caller,
            params: inputs,
            ..
        } = claim
        {
            for (j, (_, callee)) in program.claims.iter().enumerate() {
                if let Obligation::Function {
                    implementation,
                    contract,
                    params,
                    ..
                } = callee
                {
                    if statuses[j] != Status::Proved
                        || !program.callees[caller].contains(implementation)
                    {
                        continue;
                    }
                    let args = if program.recursive.contains(implementation) {
                        "n"
                    } else if program.folds.contains_key(implementation) && params.len() == 1 {
                        "xs"
                    } else if program.folds.contains_key(implementation) {
                        "s xs"
                    } else {
                        continue;
                    };
                    if program.folds.contains_key(implementation) && inputs == params {
                        same_inputs.push(j);
                    }
                    let mut requirements = String::new();
                    let mut evidence = String::new();
                    for (k, (var, ty)) in args.split_whitespace().zip(params).enumerate() {
                        if let Some(condition) = input_condition(program, *ty, var) {
                            write!(requirements, "{condition} → ")?;
                            write!(evidence, " h{k}")?;
                        }
                    }
                    writeln!(code,"  have law{j} : ∀ {args}, {requirements}Outcome.check (f{implementation} {args}) (f{contract} {args}) = true := fun {args}{evidence} => (Outcome.meets_iff _ _).mp (checked{j} {args}{evidence})")?;
                }
            }
        }
        match claim {
            Obligation::Guard(_) => writeln!(
                code,
                "  exact (valid_iff p{i}).mpr ((verify p{i}).mp (by decide))"
            )?,
            Obligation::Function {
                implementation,
                contract,
                ..
            } if program.recursive.contains(implementation) => {
                writeln!(code,"  apply Outcome.descent_contract base{implementation} recur{implementation} f{contract}
  · intro n h
    simp_all (config := {{contextual := true}}) [Outcome.meets_iff, Outcome.check] <;> grind
  · intro n h previous ih
    simp_all (config := {{contextual := true}}) [Outcome.meets_iff, Outcome.check] <;> grind")?;
            }
            Obligation::Function { .. } if fold.is_some() => {
                fold.unwrap().induction(code, i, program)?;
            }
            Obligation::Function {
                implementation,
                contract,
                params,
                ..
            } if params.len() <= 3
                && params.iter().all(|p| matches!(p, Sort::Bool))
                && program.callees[implementation].is_disjoint(&program.recursive) =>
            {
                // A closed expression (or a small, entirely boolean
                // domain) can be fully reduced in the kernel. This
                // includes arithmetic with concrete rounding steps.
                writeln!(code, "  unfold claim{i}")?;
                for j in 0..params.len() {
                    writeln!(code, "  all_goals intro b{j}; cases b{j}")?;
                }
                let args = " _".repeat(params.len());
                writeln!(code, "  all_goals apply (Outcome.meets_iff (f{implementation}{args}) (f{contract}{args})).mpr\n  all_goals decide +kernel")?;
            }
            Obligation::Function {
                params,
                implementation,
                contract,
                ..
            } => {
                writeln!(code, "  unfold claim{i}")?;
                for j in 0..params.len() {
                    writeln!(code, "  intro x{j}")?;
                }
                // Specialize quantified bounds before splitting on the
                // input shape. This preserves membership facts for the
                // same list even when a caller uses a different bound.
                for j in &same_inputs {
                    let args = (0..params.len())
                        .map(|k| format!(" x{k}"))
                        .collect::<String>();
                    writeln!(code, "  have localLaw{j} := law{j}{args}")?;
                }
                for (j, sort) in params.iter().enumerate() {
                    if input_condition(program, *sort, "").is_some() {
                        writeln!(code, "  intro domain{j}")?;
                    }
                }
                for (j, sort) in params.iter().enumerate() {
                    if let Sort::Labels(idx) = sort {
                        let patterns = vec!["rfl"; program.labels[*idx].len()].join(" | ");
                        writeln!(code,"  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at domain{j}\n  all_goals rcases domain{j} with {patterns}")?;
                    }
                    if let Sort::Record(id) = sort {
                        writeln!(code, "  all_goals cases x{j} using Record{id}.split")?;
                    } else if matches!(sort, Sort::Number | Sort::Union(_)) {
                        writeln!(code, "  all_goals cases x{j}")?;
                    }
                }
                if same_inputs.is_empty() {
                    abstract_large(code, program, Goal::Meets(*implementation, *contract))?;
                    // Destruct a sequence only when necessary. A cons
                    // still has an arbitrary tail. This exposes the
                    // missing and present cases of a head lookup.
                    let mut cases = String::new();
                    for (j, sort) in params.iter().enumerate() {
                        if matches!(sort, Sort::Array(_) | Sort::Text | Sort::Bool) {
                            write!(cases, " | cases x{j} <;> simp_all <;> grind")?;
                        }
                    }
                    // Large conjunctions can exhaust the contextual
                    // simplifier. Give grind the original case split.
                    // A projection may select its variant from several
                    // boolean fields. Expose nested decisions if the
                    // solver cannot close the unsplit goal.
                    let direct = format!("(first | simp_all (config := {{contextual := true}}) [Outcome.meets_iff, Outcome.check] | simp [Outcome.meets_iff, Outcome.check]) <;> (first | grind{cases} | (repeat' (split <;> simp_all)) <;> grind)");
                    if params.iter().any(|t| matches!(t, Sort::Array(_))) {
                        // Split on a size check before simplifying dependent
                        // predicates. A single range proof can then justify
                        // every access in an indexed quantifier.
                        writeln!(code, "  all_goals first")?;
                        if super::uses(program, *implementation, "Term.reduceIndexed")
                            || super::uses(program, *contract, "Term.reduceIndexed")
                        {
                            indexed_reduce(code, params)?;
                        }
                        if super::uses(program, *implementation, "Term.reduce ")
                            || super::uses(program, *implementation, "Term.fold ")
                            || super::uses(program, *contract, "Term.fold ")
                            || super::uses(program, *contract, "Term.reduce ")
                        {
                            let reads_element = ["Term.atIndex", "Term.fromEnd", "Term.byNumber"]
                                .iter()
                                .any(|op| super::uses(program, *implementation, op));
                            reduce(code, params, reads_element)?;
                        }
                        if super::uses(program, *implementation, "Term.mapIndexed") {
                            indexed_map(code, params)?;
                        }
                        writeln!(code, "    | simp [Outcome.meets_iff, Outcome.check] <;> split <;> simp (disch := (first | omega | intros; simp; omega)) <;> grind
    | {direct}")?;
                    } else {
                        writeln!(code, "  all_goals {direct}")?;
                    }
                } else {
                    // simp_all would remove the specialized hypotheses as
                    // redundant consequences of their universal versions.
                    writeln!(code,"  all_goals simp (config := {{contextual := true}}) [Outcome.meets_iff, Outcome.check] at * <;> grind")?;
                }
            }
        }
        if interpreted.contains(&i) {
            typing::result(code, program, i, claim)?;
        }
        if !local_rules.is_empty() {
            code.push_str("end\n");
        }
        code.push_str("-- end obligation\n");
    }

    Ok(())
}
