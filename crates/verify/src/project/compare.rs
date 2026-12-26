//! Compare two independent snapshots. A name exported only by a dependency
//! is not in the entry point's interface, even when it occurs in both
//! assembled programs.
use super::Project;
use crate::{program::Program, proof, Result};
use std::{collections::BTreeSet, path::Path};

impl Project {
    pub(crate) fn entry_exports(&self) -> BTreeSet<&str> {
        self.modules
            .iter()
            .filter(|m| m.name == self.entry)
            .flat_map(|m| &m.values)
            .filter(|v| v.exported)
            .map(|v| v.name.as_str())
            .collect()
    }
}

fn snapshot(work: &Path, entry: &Path) -> Result<(Project, Program)> {
    let project = Project::load(entry)?;
    let program = project.translate()?;
    let scratch = tempfile::tempdir_in(work)?;
    project.check(scratch.path())?;
    Ok((project, program))
}

pub(crate) fn verify(
    work: &Path,
    old: &Path,
    new: &Path,
    relation: proof::Relation,
    with_js: bool,
    format: proof::Model,
) -> Result<(usize, usize, proof::Comparison)> {
    let (before, first) =
        snapshot(work, old).map_err(|e| format!("original project {}: {e}", old.display()))?;
    let (after, second) =
        snapshot(work, new).map_err(|e| format!("replacement project {}: {e}", new.display()))?;
    let comparison = proof::compare_projects(
        work,
        (&first, &before),
        (&second, &after),
        format,
        relation,
        with_js,
    )?;
    Ok((first.claims.len(), second.claims.len(), comparison))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ROOT;

    #[test]
    fn project_exports_include_only_values_declared_by_the_entry() -> Result<()> {
        let dir = ROOT.join("proofs/project");
        for (name, expected) in [
            ("main.ts", vec!["fee"]),
            ("reordered.ts", vec!["fee"]),
            ("hidden.ts", vec![]),
        ] {
            let project = Project::load(&dir.join(name))?;
            assert_eq!(
                project.entry_exports().into_iter().collect::<Vec<_>>(),
                expected
            );
            // A dependency export is public when viewed as a flat file.
            assert!(project.translate()?.exports.contains("magnitude"));
        }
        Ok(())
    }

    #[test]
    #[ignore = "requires Lean and the release tsc-rs CLI"]
    fn project_export_loss_refutes_the_interface_without_js() -> Result<()> {
        let dir = ROOT.join("proofs/project");
        let temp = tempfile::tempdir()?;
        let work = temp.path().canonicalize()?;
        let (old, new, result) = verify(
            &work,
            &dir.join("main.ts"),
            &dir.join("hidden.ts"),
            proof::Relation::Equivalent,
            false,
            proof::Model::Standalone,
        )?;
        assert_eq!((old, new), (4, 4));
        assert!(result.difference.is_none());
        assert!(result.unknown.is_empty());
        assert_eq!(result.export_changes, ["fee: project entry export removed"]);
        let code = result.certificate;
        assert!(code.contains("#print axioms exports_forward_missing0_call\n"));
        assert!(code.contains("theorem project_comparison : Source.Project.Versions.Equivalent"));
        assert!(code.contains(
            "theorem project_public_comparison : ¬ Source.Project.Versions.PublicEquivalent"
        ));
        assert!(!code.contains("#print axioms emitted_public_comparison\n"));
        Ok(())
    }

    #[test]
    #[ignore = "requires Lean and the release tsc-rs CLI"]
    fn project_refinement_can_move_a_calculation_to_a_new_dependency() -> Result<()> {
        use std::fs;
        let dir = tempfile::tempdir()?;
        let old = dir.path().join("old.ts");
        let new = dir.path().join("new.ts");
        fs::write(
            &old,
            "export function step(x: bigint): bigint { return x; }
            function step_ensures(x: bigint, y: bigint): boolean { return y >= x && y <= x + 1n; }",
        )?;
        fs::write(
            dir.path().join("lib.ts"),
            "export function inc(x: bigint): bigint { return x + 1n; }
            function inc_ensures(x: bigint, y: bigint): boolean { return y === x + 1n; }",
        )?;
        fs::write(
            &new,
            "import { inc } from './lib.js';
            export function step(x: bigint): bigint { return inc(x); }
            function step_ensures(x: bigint, y: bigint): boolean { return y === x + 1n; }",
        )?;
        let temp = tempfile::tempdir()?;
        let work = temp.path().canonicalize()?;
        let (a, b, result) = verify(
            &work,
            &old,
            &new,
            proof::Relation::Refinement,
            true,
            proof::Model::Standalone,
        )?;
        assert_eq!((a, b), (1, 2));
        assert!(result.difference.is_none());
        assert!(result.unknown.is_empty());
        assert!(result.export_changes.is_empty());
        let code = result.certificate;
        for name in [
            "Original.project_checked",
            "Replacement.project_checked",
            "Original.project_emission",
            "Replacement.project_emission",
            "project_client_reuse",
            "project_client_property",
            "emitted_client_property",
            "project_public_comparison",
            "emitted_public_comparison",
        ] {
            assert!(code.contains(&format!("#print axioms {name}\n")), "{name}");
        }
        assert!(code.contains(
            "theorem emitted_public_comparison : Source.Project.Versions.EmittedPublicRefines"
        ));
        Ok(())
    }
}
