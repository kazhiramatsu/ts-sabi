//! Symbolic witnesses at the native length limit. The Lean proof uses
//! existence and a length equality. It never enumerates the array or string.
mod alternative;
use super::arguments;
use super::{direct, input_condition, uses, Goal, Obligation, Program, Result};
use arguments::{arguments, Arguments, Scope, POST_LIMITS};
use std::fmt::Write;

#[derive(Clone, Copy)]
pub(super) enum Boundary {
    Array,
    ArrayPost,
    Text,
    TextPost,
}

impl Boundary {
    const ALL: [Self; 4] = [Self::Array, Self::ArrayPost, Self::Text, Self::TextPost];

    fn tag(self) -> &'static str {
        match self {
            Self::Array => "capacity",
            Self::ArrayPost => "limitPost",
            Self::Text => "textCapacity",
            Self::TextPost => "textPost",
        }
    }

    pub(super) fn parse(hint: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|kind| kind.tag() == hint)
    }

    fn verdict(self) -> &'static str {
        match self {
            Self::Array => "(.implementation .capacity)",
            Self::ArrayPost => ".rejected",
            Self::Text => "(.implementation .textCapacity)",
            Self::TextPost => "(.contract .textCapacity)",
        }
    }
}

struct Witness {
    body: String,
    message: String,
}

fn witness(program: &Program, i: usize, kind: Boundary, source: bool) -> Result<Option<Witness>> {
    let Obligation::Function {
        implementation,
        params,
        contract,
        result,
    } = &program.claims[i].1
    else {
        return Ok(None);
    };
    let text = matches!(kind, Boundary::Text | Boundary::TextPost);
    let post = matches!(kind, Boundary::ArrayPost | Boundary::TextPost);
    let term = match kind {
        Boundary::Text | Boundary::TextPost => "Term.concatText",
        Boundary::ArrayPost => "Term.arrayLiteral",
        Boundary::Array => "Term.makeArray",
    };
    if !uses(
        program,
        if text && post {
            *contract
        } else {
            *implementation
        },
        term,
    ) {
        return Ok(None);
    }
    let Some((mut body, values)) = arguments(program, params, text, Scope::All)? else {
        return Ok(None);
    };
    let args = values.args();
    let call = format!("(f{implementation}{args})");
    let mut valid_result = "";
    if post {
        if let Some(domain) = input_condition(program, *result, &format!("{call}.value")) {
            writeln!(
                body,
                "have outputValid : {domain} := by
  simp [*] <;> (first | assumption | omega | grind)"
            )?;
            valid_result = " outputValid";
        }
    }
    let spec = format!("(f{contract}{args} {call}.value)");
    let (reason, lemma, contradiction) = if matches!(kind, Boundary::TextPost) {
        writeln!(
            body,
            "have violated : {call}.ok = true ∧ {spec}.failure = some Fault.textCapacity := by
  simp [Outcome.failure, *] <;> grind"
        )?;
        (
            "string exceeds the UTF-16 length limit in contract",
            "failed_post",
            format!("Outcome.excludes_post_failure (body := {call}) (post := f{contract}{args}) violated"),
        )
    } else if post {
        writeln!(
            body,
            "have violated : {call}.ok = true ∧ {spec}.ok = true ∧ {spec}.value = false := by
  simp [*] <;> grind"
        )?;
        (
            "postcondition false at the native array length limit",
            "false_post",
            format!("Outcome.excludes_false (body := {call}) (post := f{contract}{args}) violated"),
        )
    } else {
        let fault = if text { "textCapacity" } else { "capacity" };
        let fold = if text && program.folds.contains_key(implementation) {
            let start = if params.len() == 1 {
                "Outcome.start, "
            } else {
                ""
            };
            format!("f{implementation}, {start}Outcome.fold, ")
        } else {
            String::new()
        };
        writeln!(
            body,
            "have violated : {call}.failure = some Fault.{fault} := by
  simp [Outcome.failure, {fold}*] <;> grind"
        )?;
        (
            if text {
                "string exceeds the UTF-16 length limit in implementation"
            } else {
                "array exceeds the native length limit in implementation"
            },
            "failed_body",
            "Outcome.excludes_failure violated".to_owned(),
        )
    };
    if source {
        let proof = values.proof();
        let witness = if post {
            let output = direct::constructor(*result);
            format!("⟨⟨_, _, signature{i}.1, signature{i}.2, {proof},
  Source.Scalar.produces (interpret{implementation}{args}) (fun _ => {output} _{valid_result} .nil)⟩,
  by decide, Source.Scalar.judge_iff.mp ?_⟩")
        } else {
            format!("Source.Scalar.implementation_fault signature{i}.1 signature{i}.2 ({proof}) ?_")
        };
        writeln!(
            body,
            "refine ⟨[{}], {witness}⟩
rw [evaluation{i}]
exact congrArg some (Term.{lemma} (src{implementation}{args}) (src{contract}{args}) violated)",
            values.data()
        )?;
    } else {
        let evidence = values.evidence();
        writeln!(body, "exact fun h => {contradiction} (h{args}{evidence})")?;
    }
    Ok(Some(Witness {
        body,
        message: format!("({}), {reason}", values.display()),
    }))
}

pub(super) fn emit(
    code: &mut String,
    program: &Program,
    i: usize,
    kind: Boundary,
    source: bool,
) -> Result<String> {
    let Witness { body, message } =
        witness(program, i, kind, source)?.ok_or("invalid capacity witness")?;
    if source {
        let Obligation::Function {
            implementation,
            contract,
            ..
        } = program.claims[i].1
        else {
            return Err("invalid capacity task".into());
        };
        let verdict = kind.verdict();
        writeln!(code, "theorem source_cause{i} : ∃ inputs,
    Source.Scalar.Counterexample sourceText declarations {implementation} {contract} inputs {verdict} := by")?;
    } else {
        writeln!(code, "theorem failed{i} : ¬ claim{i} := by")?;
    }
    for line in body.lines() {
        writeln!(code, "  {line}")?;
    }
    if source {
        writeln!(
            code,
            "theorem failed{i} : ¬ claim{i} := by
  obtain ⟨_, bad⟩ := source_cause{i}
  exact fun h => bad.refutes (aligned{i}.mp (bridge{i}.mp h))"
        )?;
    }
    Ok(message)
}

pub(super) fn probe(code: &mut String, program: &Program, i: usize) -> Result<()> {
    for kind in Boundary::ALL {
        let tag = kind.tag();
        let Some(proof) = witness(program, i, kind, false)? else {
            continue;
        };
        writeln!(
            code,
            "example : True := by\n  first\n  | have result : ¬ claim{i} := by"
        )?;
        for line in proof.body.lines() {
            writeln!(code, "      {line}")?;
        }
        writeln!(code, "    trace \"{tag} {i}\"\n    trivial\n  | trivial")?;
    }
    Ok(())
}

pub(super) fn post_key(key: &str) -> bool {
    POST_LIMITS.iter().any(|(tag, _, _)| key == *tag)
}

fn post_witness(
    program: &Program,
    i: usize,
    tag: &str,
    goal: Goal,
    source: bool,
) -> Result<Option<Witness>> {
    let Obligation::Function {
        implementation,
        contract,
        params,
        result,
    } = &program.claims[i].1
    else {
        return Ok(None);
    };
    let &(_, text, scope) = POST_LIMITS
        .iter()
        .find(|(name, ..)| *name == tag)
        .ok_or("invalid specification boundary")?;
    let term = match goal {
        Goal::Unique => ".length",
        Goal::Total if text => "Term.concatText",
        Goal::Total => "Term.makeArray",
    };
    if !uses(program, *contract, term) {
        return Ok(None);
    }
    let mut sorts = params.clone();
    sorts.push(*result);
    let Some((body, values)) = arguments(program, &sorts, text, scope)? else {
        return Ok(None);
    };
    let post = Post {
        i,
        implementation: *implementation,
        contract: *contract,
        source,
        body,
        values,
    };
    match goal {
        Goal::Unique => post.alternative(program, scope),
        Goal::Total => post.failure(text).map(Some),
    }
}

struct Post {
    i: usize,
    implementation: usize,
    contract: usize,
    source: bool,
    body: String,
    values: Arguments,
}

fn theorem(claim: &str, body: &str) -> String {
    format!(
        "theorem {claim} := by\n  {}\n",
        body.trim_end().replace('\n', "\n  ")
    )
}

impl Post {
    fn failure(self, text: bool) -> Result<Witness> {
        let Post {
            i,
            contract,
            source,
            mut body,
            values,
            ..
        } = self;
        let args = values.args();
        let reason = if text { "textCapacity" } else { "capacity" };
        writeln!(
            body,
            "have bad : (f{contract}{args}).failure = some Fault.{reason} := by
  simp [Outcome.failure, *] <;> grind"
        )?;
        if source {
            let proof = values.proof();
            let data = values.data();
            writeln!(
                body,
                "refine ⟨[{data}], _, signature{i}.2, {proof}, ?_⟩
exact Source.Scalar.post_failed (interpret{contract}{args}) bad"
            )?;
            body = theorem(&format!("partialPost{i} : Source.Scalar.HasPostFault sourceText declarations {contract} .{reason}"), &body);
        }
        let detail = super::refutation::fault_detail(reason)?;
        Ok(Witness {
            body,
            message: format!("partial specification ({}), {detail}", values.display()),
        })
    }
}

pub(super) fn post(
    code: &mut String,
    program: &Program,
    i: usize,
    tag: &str,
    goal: Goal,
) -> Result<String> {
    let witness =
        post_witness(program, i, tag, goal, true)?.ok_or("invalid specification boundary")?;
    code.push_str(&witness.body);
    Ok(witness.message)
}

pub(super) fn probe_post(code: &mut String, program: &Program, i: usize, goal: Goal) -> Result<()> {
    let label = match goal {
        Goal::Unique => "boundaryUnique",
        Goal::Total => "boundaryPost",
    };
    for (key, ..) in POST_LIMITS {
        let Some(proof) = post_witness(program, i, key, goal, false)? else {
            continue;
        };
        writeln!(
            code,
            "example : True := by\n  first\n  | {}",
            proof.body.trim_end().replace('\n', "\n    ")
        )?;
        writeln!(
            code,
            "    trace \"{label} {i} {key}\"\n    trivial\n  | trivial"
        )?;
    }
    Ok(())
}
