//! UMD checks its ambient API separately. Type imports use exactly two
//! adjacent snapshots, with no other module pulled into the program.
use super::{group, inspect::descendants, javascript, program, Feature, Result, K};
use std::{
    fs,
    path::{Path, PathBuf},
};
use tsc_syntax::{NodeArena, NodeId};

#[derive(Debug)]
pub(crate) struct Declaration {
    pub(super) feature: Feature,
    text: String,
}

impl Feature {
    pub(crate) fn needs_declaration(self) -> bool {
        matches!(self, Self::Umd | Self::ImportTypes)
    }

    pub(crate) fn declaration_path(self, source: &Path) -> Option<PathBuf> {
        match self {
            Self::Umd => Some(source.with_extension("d.ts")),
            Self::ImportTypes => Some(source.with_file_name("types.d.ts")),
            _ => None,
        }
    }
}

// For a literal ./types.js the bundler resolver tries these implementations
// before types.d.ts. Check the original location before staging as input.ts.
// Metadata follows file links and respects the volume's case sensitivity.
fn check_sibling(source: &Path) -> Result<()> {
    for name in ["types.ts", "types.tsx"] {
        let candidate = source.with_file_name(name);
        let shadows = match fs::metadata(&candidate) {
            Ok(metadata) => metadata.is_file(),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => false,
            Err(e) => return Err(format!("cannot check {}: {e}", candidate.display()).into()),
        };
        if source == candidate || shadows {
            return Err(format!(
                "{} takes precedence over types.d.ts for ./types.js",
                candidate.display()
            )
            .into());
        }
    }
    Ok(())
}

impl Declaration {
    pub(crate) fn read(feature: Feature, source: &Path, path: &Path) -> Result<Self> {
        if !feature.needs_declaration() || !path.to_string_lossy().ends_with(".d.ts") {
            return Err("expected a declaration file (.d.ts)".into());
        }
        if feature == Feature::ImportTypes {
            if !path.file_name().is_some_and(|p| p == "types.d.ts") {
                return Err("expected types.d.ts for ./types.js".into());
            }
            check_sibling(source)?;
        }
        let text = fs::read_to_string(path)?;
        let file = program::parse_declaration(&text)?;
        let a = &file.arena;
        let body = a
            .node(file.root)
            .as_source_file()
            .and_then(|f| f.statements)
            .ok_or("missing declarations")?;
        let [first, rest @ ..] = a.node_array(body).nodes else {
            return Err("empty declaration".into());
        };
        if feature == Feature::ImportTypes {
            // No declaration in this primitive-only grammar needs a
            // quoted literal, including a module specifier.
            let allowed = |&id| {
                matches!(
                    a.node(id).kind,
                    K::TypeAliasDeclaration | K::ModuleDeclaration
                )
            };
            if !a.node_array(body).nodes.iter().all(allowed)
                || descendants(a, file.root)
                    .any(|id| matches!(a.node(id).kind, K::ImportType | K::StringLiteral))
            {
                return Err("expected closed type and namespace declarations".into());
            }
            return Ok(Self { feature, text });
        }
        if a.node(*first).kind != K::NamespaceExportDeclaration
            || rest.is_empty()
            || !rest.iter().all(|&id| {
                matches!(
                    a.node(id).kind,
                    K::FunctionDeclaration | K::ModuleDeclaration | K::ExportAssignment
                )
            })
        {
            return Err("expected export as namespace followed by the UMD API".into());
        }
        Ok(Self { feature, text })
    }

    pub(crate) fn text(&self) -> &str {
        &self.text
    }

    fn with_inputs<T>(
        &self,
        binary: &Path,
        work: &Path,
        source: &str,
        run: impl FnOnce(&Path) -> Result<T>,
    ) -> Result<T> {
        let dir = tempfile::tempdir_in(work)?;
        if self.feature == Feature::ImportTypes {
            let input = crate::Language::Ts.snapshot();
            javascript::check_input(&work.join(input), source)?;
            let implementation = dir.path().join(input);
            let sibling = dir.path().join("types.d.ts");
            fs::write(&implementation, source)?;
            fs::write(&sibling, self.text())?;
            let result = run(dir.path())?;
            javascript::check_input(&implementation, source)?;
            javascript::check_input(&sibling, self.text())?;
            return Ok(result);
        }
        let file = dir.path().join("api.d.ts");
        fs::write(&file, self.text())?;
        crate::typecheck_for(binary, &file, crate::ModuleTarget::Script)?;
        run(work)
    }

    pub(crate) fn check(&self, binary: &Path, work: &Path, source: &str) -> Result<()> {
        self.with_inputs(binary, work, source, |dir| {
            crate::typecheck_for(
                binary,
                &dir.join(crate::Language::Ts.snapshot()),
                self.feature.target(),
            )
        })
    }

    pub(crate) fn emit(&self, work: &Path, source: &str) -> Result<String> {
        self.with_inputs(&crate::compiler(), work, source, |dir| {
            javascript::emit_language(dir, source, crate::Language::Ts, self.feature.target())
        })
    }
}

// Read the complete factory body, including non-exported functions.
// The Lean reader additionally checks the wrapper, the public names,
// parameter types, result types, and the exact emission.
pub(super) fn names(a: &NodeArena, items: &[NodeId]) -> Result<Vec<String>> {
    let [module, define, global, wrapper] = items else {
        return Err("expected the UMD host declarations and one wrapper".into());
    };
    if ![module, define, global]
        .iter()
        .all(|&&id| a.node(id).kind == K::VariableStatement)
    {
        return Err("expected UMD host variables".into());
    }
    let args = a
        .node(*wrapper)
        .as_expression_statement()
        .and_then(|stmt| stmt.expression)
        .and_then(|id| a.node(id).as_call_expression())
        .and_then(|call| call.arguments)
        .ok_or("expected an invocation of the UMD wrapper")?;
    let [arg] = a.node_array(args).nodes else {
        return Err("expected one UMD factory argument".into());
    };
    let body = a
        .node(*arg)
        .as_function_expression()
        .and_then(|f| f.body)
        .and_then(|id| a.node(id).as_block())
        .and_then(|block| block.statements)
        .ok_or("expected a UMD factory body")?;
    let [functions @ .., ret] = a.node_array(body).nodes else {
        return Err("missing UMD exports".into());
    };
    if a.node(*ret).kind != K::ReturnStatement
        || functions
            .iter()
            .any(|&id| a.node(id).kind != K::FunctionDeclaration)
    {
        return Err("expected UMD factory functions followed by a return".into());
    }
    group::scoped_names(a, functions)
}
