//! The two entry modules need not have the same name or dependency order.
//! Transfer the public comparison to their separately emitted JS graphs.
use super::{scalars, Obligation, Result, Side};
use std::fmt::Write;

pub(super) const ARGS: &str =
    "Original.projectModules Original.projectEntry Replacement.projectModules Replacement.projectEntry";
const OUTPUTS: &str = "Original.projectModules Original.emittedModules Original.projectEntry
    Replacement.projectModules Replacement.emittedModules Replacement.projectEntry";
const CHECKED: &str = "Original.project_checked Replacement.project_checked";
const EMISSIONS: &str = "Original.project_emission Replacement.project_emission";

// A typed implementation has an inhabited input domain. Demonstrate an
// actual public call that disappears. Guards and exported postconditions
// still receive an export-set witness even if this argument is unavailable.
pub(super) fn lost_call(
    code: &mut String,
    audits: &mut Vec<String>,
    from: Side<'_>,
    to: Side<'_>,
    key: &str,
    witness: &str,
    with_js: bool,
) -> Result<()> {
    let Some(index) = from.index(key) else {
        return Ok(());
    };
    let Obligation::Function {
        implementation,
        contract,
        ..
    } = from.program.claims[index].1
    else {
        return Ok(());
    };
    let a = from.namespace;
    let b = to.namespace;
    let n = format!("{:?}", scalars(key));
    writeln!(
        code,
        "theorem {witness}_call :
    ∃ xs r v, Source.Project.PublicRequest {a}.projectModules {a}.projectEntry (.call {n} xs) r ∧
      Source.Scalar.Inputs [r] [v] ∧
      Source.Project.runPublic {a}.projectModules {a}.projectEntry
        (Source.Comparison.observeCall {n} xs) = some ([(.call {n} xs, v)], v) ∧
      Source.Project.runPublic {b}.projectModules {b}.projectEntry
        (Source.Comparison.observeCall {n} xs) = none :=
  {a}.project_typed.lost_call (i := {implementation}) (j := {contract})
    ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)"
    )?;
    audits.push(format!("{witness}_call"));
    if with_js {
        writeln!(
            code,
            "theorem {witness}_emitted_call :
    ∃ xs r v, Source.Project.PublicEmittedRequest {a}.projectModules {a}.emittedModules
      {a}.projectEntry (.call {n} xs) r ∧ Source.Scalar.Inputs [r] [v] ∧
      Source.Project.runEmitted {a}.projectModules {a}.emittedModules {a}.projectEntry
        (Source.Comparison.observeCall {n} xs) = some ([(.call {n} xs, v)], v) ∧
      Source.Project.runEmitted {b}.projectModules {b}.emittedModules {b}.projectEntry
        (Source.Comparison.observeCall {n} xs) = none :=
  {a}.project_emission.lost_call {b}.project_emission {a}.emitted_typed
    (i := {implementation}) (j := {contract}) ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)"
        )?;
        audits.push(format!("{witness}_emitted_call"));
    }
    Ok(())
}

pub(super) fn emit(
    code: &mut String,
    audits: &mut Vec<String>,
    goal: &str,
    law: &str,
    refuted: bool,
    public_refuted: bool,
) -> Result<()> {
    for (prefix, kind, negative) in [("", "", refuted), ("public_", "Public", public_refuted)] {
        let name = format!("emitted_{prefix}comparison");
        let transfer = format!("(Source.Project.Emission.{prefix}{law}_iff {EMISSIONS})");
        let statement = format!("Source.Project.Versions.Emitted{kind}{goal} {OUTPUTS}");
        if negative {
            writeln!(
                code,
                "theorem {name} : ¬ {statement} :=
  fun h => project_{prefix}comparison ({transfer}.mp h)"
            )?;
        } else {
            writeln!(
                code,
                "theorem {name} : {statement} :=
  {transfer}.mpr project_{prefix}comparison"
            )?;
        }
        audits.push(name);
    }
    Ok(())
}

pub(super) fn clients(
    code: &mut String,
    audits: &mut Vec<String>,
    equivalent: bool,
    with_js: bool,
) -> Result<()> {
    if !equivalent {
        writeln!(code, "theorem project_client_reuse {{output : Source.Scalar.Kind}} {{c : Source.Client}}
    {{goal : Source.Client.Property}}
    (proof : Source.Client.Ensures beforeFile output c
      fun vs x => Source.Project.Public Original.projectModules Original.projectEntry vs ∧ goal vs x) :
    Source.Client.Ensures afterFile output c fun vs x =>
      Source.Project.Public Replacement.projectModules Replacement.projectEntry vs ∧
        Source.Client.Trace beforeFile c vs x ∧ goal vs x :=
  project_public_comparison.reuse {CHECKED} proof")?;
        audits.push("project_client_reuse".into());
    }
    for output in [false, true]
        .into_iter()
        .filter(|output| !output || with_js)
    {
        let (name, suffix, arguments) = if output {
            ("emitted", "emitted_", format!("{CHECKED} {EMISSIONS}"))
        } else {
            ("project", "", CHECKED.into())
        };
        let run = |side: &str| {
            if output {
                format!("Source.Project.runEmitted {side}.projectModules {side}.emittedModules {side}.projectEntry c")
            } else {
                format!("Source.Project.runPublic {side}.projectModules {side}.projectEntry c")
            }
        };
        let before = run("Original");
        let after = run("Replacement");
        if equivalent {
            writeln!(
                code,
                "theorem {name}_client_eq {{output : Source.Scalar.Kind}} {{c : Source.Client}}
    (typed : Source.Client.Typed beforeFile output c) :
    {before} = {after} :=
  project_public_comparison.run_{suffix}eq {arguments} typed"
            )?;
            audits.push(format!("{name}_client_eq"));
        }
        let old_run = if equivalent {
            format!("{before} = some (vs, x) ∧\n      ")
        } else {
            String::new()
        };
        writeln!(code, "theorem {name}_client_property {{output : Source.Scalar.Kind}} {{c : Source.Client}}
    {{goal : Source.Client.Property}}
    (proof : Source.Client.Ensures beforeFile output c
      fun vs x => Source.Project.Public Original.projectModules Original.projectEntry vs ∧ goal vs x) :
    ∃ vs x, {old_run}{after} = some (vs, x) ∧
      Source.Scalar.Inputs [output] [x] ∧ Source.Client.Trace beforeFile c vs x ∧ goal vs x :=
  project_public_comparison.{suffix}property {arguments} proof")?;
        audits.push(format!("{name}_client_property"));
    }
    Ok(())
}
