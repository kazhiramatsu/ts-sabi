//! Public comparisons include the exports of a single emitted module or of
//! the selected entry point of each project. Both use the same coverage
//! and counterexample rules.
use super::{projects, scalars, Pair, Project, Relation, Result, Side};
use std::collections::BTreeSet;
use std::fmt::Write;

const ARGS: &str = "beforeFile afterFile Original.emittedText Replacement.emittedText";

#[derive(Clone, Copy)]
pub(super) enum Interface<'a> {
    Module,
    Project([&'a Project; 2], bool),
}

impl Interface<'_> {
    fn inclusion(
        self,
        code: &mut String,
        audits: &mut Vec<String>,
        changes: &mut Vec<String>,
        from: Side<'_>,
        to: Side<'_>,
        reverse: bool,
    ) -> Result<bool> {
        let (name, verb) = if reverse {
            ("exports_backward", "added")
        } else {
            ("exports_forward", "removed")
        };
        let a = from.namespace;
        let b = to.namespace;
        let (prefix, label, args, before, after) = match self {
            Self::Module => (
                "Source.JavaScript",
                "JavaScript",
                format!("{a}.emittedText {b}.emittedText"),
                from.program
                    .exports
                    .iter()
                    .map(String::as_str)
                    .collect::<BTreeSet<_>>(),
                to.program
                    .exports
                    .iter()
                    .map(String::as_str)
                    .collect::<BTreeSet<_>>(),
            ),
            Self::Project([old, new], _) => {
                let (from, to) = if reverse { (new, old) } else { (old, new) };
                (
                    "Source.Project",
                    "project entry",
                    format!(
                        "{a}.projectModules {a}.projectEntry {b}.projectModules {b}.projectEntry"
                    ),
                    from.entry_exports(),
                    to.entry_exports(),
                )
            }
        };
        let term = format!("{prefix}.PreservesExports {args}");
        // The kernel checks presence in one parsed interface and absence in
        // the other. Missing a name on the Rust side fails the positive proof.
        let mut ok = true;
        for (i, key) in before.difference(&after).enumerate() {
            ok = false;
            let witness = format!("{name}_missing{i}");
            writeln!(
                code,
                "theorem {witness} : ¬ {term} :=
  {prefix}.PreservesExports.missing (n := {:?}) (by decide +kernel) (by decide +kernel)",
                scalars(key),
            )?;
            if let Self::Project(_, with_js) = self {
                projects::lost_call(code, audits, from, to, key, &witness, with_js)?;
            }
            audits.push(witness);
            changes.push(format!("{key}: {label} export {verb}"));
        }
        if ok {
            writeln!(code, "theorem {name} : {term} := by decide +kernel")?;
            audits.push(name.into());
        }
        Ok(ok)
    }

    pub(super) fn compare(
        self,
        pair: &Pair<'_>,
        code: &mut String,
        audits: &mut Vec<String>,
        refuted: bool,
    ) -> Result<Vec<String>> {
        let mut changes = Vec::new();
        let forward = self.inclusion(code, audits, &mut changes, pair.old, pair.new, false)?;
        let equivalent = pair.relation == Relation::Equivalent;
        let backward =
            !equivalent || self.inclusion(code, audits, &mut changes, pair.new, pair.old, true)?;
        let (goal, law) = if equivalent {
            ("Equivalent", "equivalent")
        } else {
            ("Refines", "refines")
        };
        let (name, scope, args, transfer) = match self {
            Self::Module => ("javascript", "Source.JavaScript", ARGS, format!(
                "(Source.JavaScript.Agrees.{law}_iff (a := beforeFile) (b := afterFile)
    Original.javascript_agrees Replacement.javascript_agrees)"
            )),
            Self::Project(..) => ("project", "Source.Project", projects::ARGS, format!(
                "(Source.Project.Checked.{law}_iff Original.project_checked Replacement.project_checked)"
            )),
        };
        let definition = format!("{scope}.Versions.{goal} {args}");
        let public = format!("{scope}.Versions.Public{goal} {args}");
        if refuted {
            let negative = pair.relation.negative();
            writeln!(
                code,
                "theorem {name}_comparison : ¬ {definition} :=
  fun h => {negative} ({transfer}.mp h)"
            )?;
        } else {
            writeln!(
                code,
                "theorem {name}_comparison : {definition} :=
  {transfer}.mpr source_{law}"
            )?;
        }
        audits.push(format!("{name}_comparison"));
        let contradiction = match (refuted, forward, backward, equivalent) {
            (true, _, _, _) => Some(format!("{name}_comparison h.1")),
            (_, false, _, true) => Some("exports_forward_missing0 h.2.1".into()),
            (_, false, _, false) => Some("exports_forward_missing0 h.2".into()),
            (_, _, false, _) => Some("exports_backward_missing0 h.2.2".into()),
            _ => None,
        };
        if let Some(failure) = &contradiction {
            writeln!(
                code,
                "theorem {name}_public_comparison : ¬ {public} :=
  fun h => {failure}"
            )?;
        } else {
            let other = if equivalent { ", exports_backward" } else { "" };
            writeln!(
                code,
                "theorem {name}_public_comparison : {public} :=
  ⟨{name}_comparison, exports_forward{other}⟩"
            )?;
            match self {
                Self::Module => clients(code, audits, equivalent),
                Self::Project(_, with_js) => projects::clients(code, audits, equivalent, with_js)?,
            }
        }
        audits.push(format!("{name}_public_comparison"));
        if let Self::Project(_, true) = self {
            projects::emit(code, audits, goal, law, refuted, contradiction.is_some())?;
        }
        Ok(changes)
    }
}

fn clients(code: &mut String, audits: &mut Vec<String>, equivalent: bool) {
    if equivalent {
        code.push_str("theorem javascript_client_eq {output : Source.Scalar.Kind} {c : Source.Client}
    (typed : Source.Client.Typed beforeFile output c) :
    Source.JavaScript.runPublic beforeFile Original.emittedText c =
      Source.JavaScript.runPublic afterFile Replacement.emittedText c :=
  javascript_public_comparison.run_eq Original.javascript_agrees Replacement.javascript_agrees typed\n");
        audits.push("javascript_client_eq".into());
    } else {
        code.push_str("theorem javascript_client_reuse {output : Source.Scalar.Kind} {c : Source.Client}
    {goal : Source.Client.Property}
    (proof : Source.Client.Ensures beforeFile output c
      fun vs x => Source.JavaScript.Public Original.sourceText vs ∧ goal vs x) :
    Source.Client.Ensures afterFile output c fun vs x =>
      Source.JavaScript.Public Replacement.sourceText vs ∧ Source.Client.Trace beforeFile c vs x ∧ goal vs x :=
  javascript_public_comparison.reuse Original.javascript_agrees Replacement.javascript_agrees proof\n");
        audits.push("javascript_client_reuse".into());
    }
    code.push_str(
        "theorem javascript_client_property {output : Source.Scalar.Kind} {c : Source.Client}
    {goal : Source.Client.Property}
    (proof : Source.Client.Ensures beforeFile output c
      fun vs x => Source.JavaScript.Public Original.sourceText vs ∧ goal vs x) :
    ∃ vs x, ",
    );
    if equivalent {
        code.push_str(
            "Source.JavaScript.runPublic beforeFile Original.emittedText c = some (vs, x) ∧
      ",
        );
    }
    code.push_str("Source.JavaScript.runPublic afterFile Replacement.emittedText c = some (vs, x) ∧
      Source.Scalar.Inputs [output] [x] ∧ Source.Client.Trace beforeFile c vs x ∧ goal vs x :=
  javascript_public_comparison.property Original.javascript_agrees Replacement.javascript_agrees proof\n");
    audits.push("javascript_client_property".into());
}
