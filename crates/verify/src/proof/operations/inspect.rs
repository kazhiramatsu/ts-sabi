//! Route complete, typed source files to their dedicated Lean readers.
//! This pass checks declaration shapes for diagnostics and batch dispatch.
//! A successful inspection alone never certifies any claim.
use super::{catalog, program, Feature, Result, K};
use tsc_syntax::{NodeArena, NodeId};

pub(super) fn descendants(arena: &NodeArena, root: NodeId) -> impl Iterator<Item = NodeId> + '_ {
    let mut stack = vec![root];
    std::iter::from_fn(move || {
        let id = stack.pop()?;
        tsc_syntax::for_each_child(arena, arena.node(id), |child| {
            stack.push(child);
            false
        });
        Some(id)
    })
}

// This inexpensive hint only selects the theorem to try. Lean re-reads
// both complete modules and checks the decision independently.
pub(super) fn strict_index_bound(source: &str) -> Result<bool> {
    let file = program::parse_checked(source)?;
    let arena = &file.arena;
    let statements = arena
        .node(file.root)
        .as_source_file()
        .and_then(|s| s.statements)
        .ok_or("missing regular expression contract")?;
    let &[_, post] = arena.node_array(statements).nodes else {
        return Err("expected two declarations for lastIndex".into());
    };
    let strict = descendants(arena, post).any(|id| {
        arena
            .node(id)
            .as_binary_expression()
            .and_then(|b| b.operator_token)
            .is_some_and(|op| matches!(arena.node(op).kind, K::LessThanToken | K::GreaterThanToken))
    });
    Ok(strict)
}

fn returns_promise(arena: &NodeArena, f: NodeId) -> bool {
    descendants(arena, f).any(|call| {
        let Some(call) = arena.node(call).as_call_expression() else {
            return false;
        };
        let Some(member) = call
            .expression
            .and_then(|id| arena.node(id).as_property_access_expression())
        else {
            return false;
        };
        matches!(program::ident(arena, member.name), Ok("then" | "catch"))
            && call.arguments.is_some_and(|args| {
                arena.node_array(args).nodes.iter().any(|&arg| {
                    arena.node(arg).kind == K::ArrowFunction
                        && descendants(arena, arg).any(|id| {
                            arena
                                .node(id)
                                .as_property_access_expression()
                                .is_some_and(|m| {
                                    program::ident(arena, m.expression) == Ok("Promise")
                                        && matches!(
                                            program::ident(arena, m.name),
                                            Ok("resolve" | "reject")
                                        )
                                })
                        })
                })
            })
    })
}

fn jsx_function(arena: &NodeArena, id: NodeId, exported: bool) -> Result<String> {
    let f = arena
        .node(id)
        .as_function_declaration()
        .ok_or("expected a JSX function")?;
    let visibility = match f.modifiers {
        None => !exported,
        Some(mods) => {
            exported
                && matches!(arena.node_array(mods).nodes, [id]
            if arena.node(*id).kind == K::ExportKeyword)
        }
    };
    if !visibility
        || f.body.is_none()
        || f.asterisk_token.is_some()
        || !f
            .r#type
            .is_some_and(|ty| arena.node(ty).kind == K::BigIntKeyword)
        || !f
            .parameters
            .is_some_and(|p| arena.node_array(p).nodes.len() == 1)
    {
        return Err("expected a unary JSX function with a bigint result".into());
    }
    Ok(program::ident(arena, f.name)?.to_owned())
}

impl Feature {
    pub(crate) fn inspect(self, source: &str) -> Result<Vec<String>> {
        self.inspect_file(&program::parse_language(source, self.language())?)
    }

    // Only modes that check a user-written postcondition are eligible for
    // automatic selection. Fixed operational laws require an explicit flag.
    pub(crate) fn contract(file: &tsc_syntax::SourceFile) -> Option<(Self, Vec<String>)> {
        catalog::CONTRACTS.iter().copied().find_map(|feature| {
            feature
                .inspect_file(file)
                .ok()
                .map(|names| (feature, names))
        })
    }

    // These callback contracts can also be parsed by the direct verifier.
    // Only load the array decision procedures for programs that actually
    // call a supported method. The two Lean readers still check both bodies.
    pub(crate) fn array_callback(file: &tsc_syntax::SourceFile) -> Option<(Self, Vec<String>)> {
        let (feature, names) = Self::contract(file)?;
        if !matches!(feature, Self::ArrayMethods | Self::ArraySearch) {
            return None;
        }
        let arena = &file.arena;
        let uses_callback = descendants(arena, file.root).any(|id| {
            let method = (|| {
                let call = arena.node(id).as_call_expression()?;
                let path = arena
                    .node(call.expression?)
                    .as_property_access_expression()?;
                program::ident(arena, path.name).ok()
            })();
            matches!(
                (feature, method),
                (Self::ArrayMethods, Some("reduce"))
                    | (
                        Self::ArraySearch,
                        Some(
                            "some" | "every" | "find" | "findLast" | "findIndex" | "findLastIndex"
                        )
                    )
            )
        });
        uses_callback.then_some((feature, names))
    }

    pub(super) fn inspect_file(self, file: &tsc_syntax::SourceFile) -> Result<Vec<String>> {
        let arena = &file.arena;
        let root = arena
            .node(file.root)
            .as_source_file()
            .ok_or("missing source file")?;
        let items = arena
            .node_array(root.statements.ok_or("empty source file")?)
            .nodes;
        if self == Self::With {
            let [body, spec] = items else {
                return Err("expected one script function and its contract".into());
            };
            let mut names = Vec::new();
            for (id, count) in [(*body, 1), (*spec, 2)] {
                let f = arena
                    .node(id)
                    .as_function_declaration()
                    .ok_or("missing script function")?;
                if f.modifiers.is_some()
                    || f.asterisk_token.is_some()
                    || f.type_parameters.is_some()
                    || f.r#type.is_some()
                    || f.body.is_none()
                    || !f
                        .parameters
                        .is_some_and(|p| arena.node_array(p).nodes.len() == count)
                {
                    return Err("expected an ordinary JavaScript function".into());
                }
                names.push(program::ident(arena, f.name)?.to_owned());
            }
            if names[1] != format!("{}_ensures", names[0])
                || !descendants(arena, *body).any(|id| arena.node(id).kind == K::WithStatement)
            {
                return Err("expected a with block and matching _ensures".into());
            }
            names.pop();
            return Ok(names);
        }
        if self == Self::Umd {
            return super::umd::names(arena, items);
        }
        if self == Self::ImportTypes {
            return super::group::import_names(arena, items);
        }
        if self == Self::Variance {
            return super::types::variance(arena, items);
        }
        if self == Self::TypeLevel {
            return super::types::aliases(arena, items);
        }
        if self.generic() {
            let (actual, names) = super::types::generics(file, self.type_only())?;
            if self != actual {
                return Err("generic declarations do not match the selected reader".into());
            }
            return Ok(names);
        }
        if matches!(self, Self::Overload | Self::OverloadType) {
            return super::group::overload_names(arena, items);
        }
        if self.predicate() {
            return super::group::predicate_names(arena, items, self.assertions());
        }
        if matches!(self, Self::Namespace | Self::CommonJs) {
            return super::group::namespace_names(arena, items, self == Self::CommonJs);
        }
        let bigint_array = |ty| {
            arena
                .node(ty)
                .as_type_operator()
                .filter(|op| op.operator == K::ReadonlyKeyword)
                .and_then(|op| op.r#type)
                .and_then(|id| arena.node(id).as_array_type())
                .and_then(|a| a.element_type)
                .is_some_and(|t| arena.node(t).kind == K::BigIntKeyword)
        };
        let check_assertion = |f, post, suffix: &str, arities: &[usize]| -> Result<()> {
            let main = arena
                .node(f)
                .as_function_declaration()
                .ok_or("missing exported function")?;
            let spec = arena
                .node(post)
                .as_function_declaration()
                .ok_or("missing contract")?;
            let expected = format!("{}_{suffix}", program::ident(arena, main.name)?);
            if program::ident(arena, spec.name)? != expected
                || spec.modifiers.is_some()
                || spec.asterisk_token.is_some()
                || spec.type_parameters.is_some()
                || spec.body.is_none()
                || !spec
                    .r#type
                    .is_some_and(|t| arena.node(t).kind == K::BooleanKeyword)
                || !spec
                    .parameters
                    .is_some_and(|p| arities.contains(&arena.node_array(p).nodes.len()))
            {
                return Err(format!(
                    "expected private {expected} with matching arity and boolean result"
                )
                .into());
            }
            Ok(())
        };
        let check_post = |f, post, arities: &[usize]| check_assertion(f, post, "ensures", arities);
        let returns = matches!(self, Self::Returns | Self::AsyncReturns);
        let funcs = match (self, items) {
            (Self::RegExpIndex, [f, post]) => {
                check_post(*f, *post, &[3])?;
                if !descendants(arena, *f)
                    .any(|id| arena.node(id).kind == K::RegularExpressionLiteral)
                {
                    return Err("expected a local regular expression".into());
                }
                std::slice::from_ref(f)
            }
            (Self::RegExp | Self::RegExpPosition, [f, post]) => {
                check_post(*f, *post, &[2])?;
                for item in [*f, *post] {
                    if !descendants(arena, item)
                        .any(|id| arena.node(id).kind == K::RegularExpressionLiteral)
                    {
                        return Err("expected regular expression literals in both functions".into());
                    }
                }
                std::slice::from_ref(f)
            }
            (Self::Decorators, [f, post]) => {
                check_post(*f, *post, &[2])?;
                if !descendants(arena, *f).any(|id| arena.node(id).kind == K::Decorator) {
                    return Err("expected decorated class elements".into());
                }
                std::slice::from_ref(f)
            }
            (Self::Disposable, [f, post]) => {
                check_post(*f, *post, &[2])
                    .or_else(|_| check_assertion(*f, *post, "rejects", &[2]))?;
                if !descendants(arena, *f).any(|id| {
                    arena.node(id).as_new_expression().is_some_and(|n| {
                        matches!(
                            program::ident(arena, n.expression),
                            Ok("DisposableStack" | "AsyncDisposableStack")
                        )
                    })
                }) {
                    return Err("expected a disposable stack allocation".into());
                }
                std::slice::from_ref(f)
            }
            (Self::AsyncIteration | Self::AsyncUsing, [f, post]) => {
                check_post(*f, *post, &[2])
                    .or_else(|_| check_assertion(*f, *post, "rejects", &[2]))?;
                if !descendants(arena, *f).any(|id| {
                    arena
                        .node(id)
                        .as_for_of_statement()
                        .is_some_and(|s| s.await_modifier.is_some())
                }) {
                    return Err("expected an async iterator consumer".into());
                }
                let using = descendants(arena, *f).any(|id| {
                    let n = arena.node(id);
                    n.kind == K::VariableDeclarationList
                        && tsc_types::NodeFlags::from_bits(n.flags)
                            .intersects(tsc_types::NodeFlags::USING)
                });
                if using != (self == Self::AsyncUsing) {
                    return Err("unexpected resource declaration for iterator mode".into());
                }
                std::slice::from_ref(f)
            }
            (Self::Deferred, [f, post]) => {
                check_post(*f, *post, &[2])
                    .or_else(|_| check_assertion(*f, *post, "rejects", &[2]))?;
                if !descendants(arena, *f).any(|id| {
                    arena
                        .node(id)
                        .as_property_access_expression()
                        .is_some_and(|p| {
                            program::ident(arena, p.expression) == Ok("Promise")
                                && program::ident(arena, p.name) == Ok("withResolvers")
                        })
                }) {
                    return Err("expected Promise.withResolvers".into());
                }
                std::slice::from_ref(f)
            }
            (Self::Adoption, [f, post]) => {
                check_post(*f, *post, &[2])
                    .or_else(|_| check_assertion(*f, *post, "rejects", &[2]))?;
                if !returns_promise(arena, *f) {
                    return Err("expected a promise returned by a then or catch handler".into());
                }
                std::slice::from_ref(f)
            }
            (Self::Script, [f, post]) => {
                let args = arena
                    .node(*post)
                    .as_function_declaration()
                    .and_then(|p| p.parameters)
                    .map(|id| arena.node_array(id).nodes)
                    .ok_or("expected state observations")?;
                let [_, result, threw, reason, ..] = args else {
                    return Err("expected result, threw and reason parameters".into());
                };
                for (&arg, name) in [(result, "result"), (threw, "threw"), (reason, "reason")] {
                    let param = arena
                        .node(arg)
                        .as_parameter()
                        .ok_or("expected state observation")?;
                    if program::ident(arena, param.name)? != name {
                        return Err(format!("expected {name} parameter").into());
                    }
                }
                check_post(*f, *post, &[args.len()])?;
                std::slice::from_ref(f)
            }
            (Self::Thenable, [f, post]) => {
                check_post(*f, *post, &[2])
                    .or_else(|_| check_assertion(*f, *post, "rejects", &[2]))?;
                if !descendants(arena, *f).any(|id| arena.node(id).kind == K::GetAccessor) {
                    return Err("expected a then getter in a Promise executor".into());
                }
                std::slice::from_ref(f)
            }
            (Self::Setter | Self::Visibility, [shape, f, post])
                if arena
                    .node(*shape)
                    .as_interface_declaration()
                    .is_some_and(|d| program::ident(arena, d.name) == Ok("Outcome")) =>
            {
                check_post(*f, *post, &[4])?;
                let setter = descendants(arena, *f).any(|id| arena.node(id).kind == K::SetAccessor);
                if setter != (self == Self::Setter) {
                    return Err(format!("unexpected accessor shape for {}", self.label()).into());
                }
                std::slice::from_ref(f)
            }
            (Self::Receiver, [shape, class, f, post])
                if arena.node(*class).kind == K::ClassDeclaration
                    && arena
                        .node(*shape)
                        .as_interface_declaration()
                        .is_some_and(|d| program::ident(arena, d.name) == Ok("Outcome")) =>
            {
                check_post(*f, *post, &[3])?;
                std::slice::from_ref(f)
            }
            (Self::Factory, [shape, classes @ .., f, post])
                if classes.len() <= 1
                    && classes
                        .iter()
                        .all(|id| arena.node(*id).kind == K::ClassDeclaration)
                    && arena
                        .node(*shape)
                        .as_interface_declaration()
                        .is_some_and(|d| program::ident(arena, d.name) == Ok("Cell")) =>
            {
                check_post(*f, *post, &[3])?;
                std::slice::from_ref(f)
            }
            (Self::Resources, [f, post]) => {
                check_post(*f, *post, &[2])?;
                if !descendants(arena, *f).any(|id| {
                    let n = arena.node(id);
                    n.kind == K::VariableDeclarationList
                        && tsc_types::NodeFlags::from_bits(n.flags)
                            .intersects(tsc_types::NodeFlags::USING)
                }) {
                    return Err("expected a using declaration".into());
                }
                std::slice::from_ref(f)
            }
            (Self::Computed, [left, right, packet, sink, f, post])
                if [left, right]
                    .into_iter()
                    .all(|id| arena.node(*id).kind == K::VariableStatement)
                    && [packet, sink]
                        .into_iter()
                        .all(|id| arena.node(*id).kind == K::ClassDeclaration) =>
            {
                check_post(*f, *post, &[2, 6])?;
                std::slice::from_ref(f)
            }
            (Self::Construct, [f, post]) => {
                check_post(*f, *post, &[2])?;
                if !descendants(arena, *f).any(|id| {
                    arena
                        .node(id)
                        .as_property_access_expression()
                        .is_some_and(|a| {
                            program::ident(arena, a.expression) == Ok("Reflect")
                                && program::ident(arena, a.name) == Ok("construct")
                        })
                }) {
                    return Err("missing Reflect.construct operation".into());
                }
                std::slice::from_ref(f)
            }
            (Self::Blocks, [f, post, additional @ ..]) if additional.len() <= 1 => {
                let main = arena
                    .node(*f)
                    .as_function_declaration()
                    .ok_or("expected a function")?;
                let params = arena
                    .node_array(main.parameters.ok_or("missing parameters")?)
                    .nodes;
                if !params.iter().all(|id| {
                    arena
                        .node(*id)
                        .as_parameter()
                        .and_then(|p| p.r#type)
                        .is_some_and(|t| arena.node(t).kind == K::BigIntKeyword)
                }) {
                    return Err("expected bigint parameters".into());
                }
                check_post(*f, *post, &[params.len() + 1])?;
                if let [rejection] = additional {
                    check_assertion(*f, *rejection, "throws", &[params.len() + 1])?;
                }
                let mut effect = false;
                for id in descendants(arena, main.body.ok_or("missing body")?) {
                    let node = arena.node(id);
                    if matches!(
                        node.kind,
                        K::WhileStatement
                            | K::ForStatement
                            | K::ForOfStatement
                            | K::DoStatement
                            | K::SwitchStatement
                            | K::LabeledStatement
                            | K::ArrayBindingPattern
                            | K::ObjectBindingPattern
                            | K::NewExpression
                            | K::ArrowFunction
                            | K::FunctionExpression
                    ) || node.as_if_statement().is_some_and(|test| {
                        test.then_statement
                            .into_iter()
                            .chain(test.else_statement)
                            .any(|s| arena.node(s).kind != K::Block)
                    }) || node
                        .as_catch_clause()
                        .is_some_and(|c| c.variable_declaration.is_some())
                    {
                        return Err("expected straight-line code, braced if statements or try/catch/finally".into());
                    }
                    effect |= matches!(
                        node.kind,
                        K::TryStatement | K::ThrowStatement | K::ExpressionStatement
                    );
                }
                if !effect {
                    return Err("missing action or exception handler".into());
                }
                std::slice::from_ref(f)
            }
            (Self::AsyncSpec, [f, post, additional @ ..]) if additional.len() <= 1 => {
                let arity = arena
                    .node(*f)
                    .as_function_declaration()
                    .and_then(|f| f.parameters)
                    .map(|p| arena.node_array(p).nodes.len())
                    .ok_or("expected async function parameters")?;
                check_post(*f, *post, &[arity + 1])?;
                if let [rejection] = additional {
                    check_assertion(*f, *rejection, "rejects", &[arity + 1])?;
                }
                std::slice::from_ref(f)
            }
            (Self::Constructor, [base, child, f, post])
                if [base, child].into_iter().all(|id| {
                    arena.node(*id).kind == K::ClassDeclaration
                        && descendants(arena, *id)
                            .any(|child| arena.node(child).kind == K::Constructor)
                }) =>
            {
                check_post(*f, *post, &[2, 3, 7])?;
                std::slice::from_ref(f)
            }
            (Self::JsxContracts, [global, factory, fragment, components @ .., f, post])
                if !components.is_empty()
                    && arena.node(*global).kind == K::ModuleDeclaration
                    && arena.node(*factory).as_function_declaration().is_some_and(|fun|
                        program::ident(arena, fun.name) == Ok("h") && fun.modifiers.is_none())
                    && arena.node(*fragment).kind == K::VariableStatement
                    && descendants(arena, *f).any(|id| matches!(
                         arena.node(id).kind,
                         K::JsxElement | K::JsxFragment | K::JsxSelfClosingElement
                    )) =>
            {
                let mut names = Vec::new();
                let mut rest = components;
                while let [id, tail @ ..] = rest {
                    if arena.node(*id).kind == K::VariableStatement {
                        // The Lean readers check the UI object and its bindings.
                        rest = tail;
                        continue;
                    }
                    let [spec, tail @ ..] = tail else {
                        return Err("missing JSX component contract".into());
                    };
                    check_post(*id, *spec, &[2])?;
                    names.push(jsx_function(arena, *id, false)?);
                    rest = tail;
                }
                if names.is_empty() {
                    return Err("expected a JSX component and its contract".into());
                }
                check_post(*f, *post, &[2])?;
                names.push(jsx_function(arena, *f, true)?);
                return Ok(names);
            }
            (Self::Jsx, [global, factory, fragment, components @ .., f, post])
                if arena.node(*global).kind == K::ModuleDeclaration
                    && arena
                        .node(*factory)
                        .as_function_declaration()
                        .is_some_and(|fun| {
                            program::ident(arena, fun.name) == Ok("h") && fun.modifiers.is_none()
                        })
                    && arena.node(*fragment).kind == K::VariableStatement
                    && components.iter().all(|&id| {
                        if let Some(var) = arena.node(id).as_variable_statement() {
                            return var.modifiers.is_none() && var.declaration_list
                                .and_then(|id| arena.node(id).as_variable_declaration_list())
                                .and_then(|list| list.declarations)
                                .is_some_and(|ds| matches!(arena.node_array(ds).nodes, [id]
                                    if arena.node(*id).as_variable_declaration().is_some_and(|d|
                                        program::ident(arena, d.name) == Ok("UI") &&
                                        d.initializer.is_some_and(|init| arena.node(init).kind == K::ObjectLiteralExpression))));
                        }
                        arena.node(id).as_function_declaration().is_some_and(|fun| {
                            fun.modifiers.is_none()
                                && fun.body.is_some()
                                && fun
                                    .r#type
                                    .is_some_and(|ty| arena.node(ty).kind == K::BigIntKeyword)
                        })
                    })
                    && descendants(arena, *f).any(|id| {
                        matches!(
                            arena.node(id).kind,
                            K::JsxElement | K::JsxFragment | K::JsxSelfClosingElement
                        )
                    }) =>
            {
                check_post(*f, *post, &[2])?;
                std::slice::from_ref(f)
            }
            (Self::Enum, [enumeration, f, post])
                if arena
                    .node(*enumeration)
                    .as_enum_declaration()
                    .is_some_and(|d| {
                        d.modifiers.is_none_or(|mods| {
                            matches!(arena.node_array(mods).nodes, [modifier]
                            if arena.node(*modifier).kind == K::ConstKeyword)
                        })
                    }) =>
            {
                check_post(*f, *post, &[2])?;
                std::slice::from_ref(f)
            }
            (Self::Fluent, [base, child, f, post])
                if [base, child].into_iter().all(|id| {
                    arena.node(*id).kind == K::ClassDeclaration
                        && descendants(arena, *id).any(|node| arena.node(node).kind == K::ThisType)
                }) =>
            {
                check_post(*f, *post, &[2])?;
                std::slice::from_ref(f)
            }
            (Self::Graph, [f, post]) => {
                check_post(*f, *post, &[2])?;
                let mut allocated = 0;
                let mut variables = false;
                let mut array = false;
                for id in descendants(arena, *f) {
                    match arena.node(id).kind {
                        K::VariableDeclaration => {
                            let decl = arena
                                .node(id)
                                .as_variable_declaration()
                                .ok_or("missing graph declaration")?;
                            let binding = arena
                                .node(decl.name.ok_or("anonymous graph declaration")?)
                                .kind;
                            // A local reference can also appear inside a literal
                            // that feeds a later nested binding pattern. Modules
                            // made solely of patterns use the destructuring reader.
                            variables |= binding == K::Identifier
                                || decl
                                    .initializer
                                    .is_some_and(|v| arena.node(v).kind == K::Identifier);
                        }
                        K::ObjectLiteralExpression => allocated += 1,
                        K::ArrayLiteralExpression => array = true,
                        K::NewExpression => {
                            return Err("unexpected constructor in object graph".into())
                        }
                        _ => {}
                    }
                }
                if !variables || (!array && allocated < 2) {
                    return Err("expected nested object or array data".into());
                }
                std::slice::from_ref(f)
            }
            (Self::Local, [classes @ .., f, post])
                if classes.len() <= 2
                    && classes
                        .iter()
                        .all(|id| arena.node(*id).kind == K::ClassDeclaration) =>
            {
                let arity = arena
                    .node(*f)
                    .as_function_declaration()
                    .and_then(|decl| decl.parameters)
                    .map(|params| arena.node_array(params).nodes.len())
                    .ok_or("expected local object parameters")?;
                check_post(*f, *post, &[arity + 1])?;
                let mut local = false;
                let mut method = false;
                for id in classes
                    .iter()
                    .chain(std::iter::once(f))
                    .flat_map(|&id| descendants(arena, id))
                {
                    match arena.node(id).kind {
                        K::NewExpression | K::ObjectLiteralExpression => local = true,
                        K::MethodDeclaration => method = true,
                        K::ObjectBindingPattern | K::ArrayBindingPattern | K::Constructor =>
                            return Err("expected a local object without destructuring or explicit constructors".into()),
                        _ => {}
                    }
                }
                if !local || (classes.len() == 2 && !method) {
                    return Err("expected a local object or class allocation".into());
                }
                std::slice::from_ref(f)
            }
            (Self::ArraySparse | Self::ArrayForEach, [f, post]) => {
                let callback = descendants(arena, *f).any(|id| {
                    arena
                        .node(id)
                        .as_property_access_expression()
                        .is_some_and(|a| program::ident(arena, a.name) == Ok("forEach"))
                });
                if callback != (self == Self::ArrayForEach) {
                    return Err("unexpected array callback".into());
                }
                check_post(*f, *post, &[4])?;
                let params = arena
                    .node(*f)
                    .as_function_declaration()
                    .and_then(|f| f.parameters)
                    .map(|p| arena.node_array(p).nodes)
                    .ok_or("missing spread inputs")?;
                if !matches!(params,[xs,v,i] if arena.node(*xs).as_parameter().and_then(|p| p.r#type).is_some_and(bigint_array)
                    && arena.node(*v).as_parameter().and_then(|p| p.r#type).is_some_and(|t| arena.node(t).kind==K::BigIntKeyword)
                    && arena.node(*i).as_parameter().and_then(|p| p.r#type).is_some_and(|t| arena.node(t).kind==K::NumberKeyword))
                {
                    return Err("expected dense array, bigint and numeric key".into());
                }
                std::slice::from_ref(f)
            }
            (Self::StaticSpec, [base, child, f, post])
                if [base, child]
                    .into_iter()
                    .all(|id| arena.node(*id).kind == K::ClassDeclaration) =>
            {
                check_post(*f, *post, &[8])?;
                std::slice::from_ref(f)
            }
            (Self::Closure, [prefix @ .., f, post]) => {
                check_post(*f, *post, &[2])?;
                let body = match prefix {
                    [] => *f,
                    [factory]
                        if arena
                            .node(*factory)
                            .as_function_declaration()
                            .is_some_and(|decl| {
                                decl.modifiers.is_none()
                                    && decl.type_parameters.is_none()
                                    && decl.asterisk_token.is_none()
                                    && decl
                                        .r#type
                                        .is_some_and(|t| arena.node(t).kind == K::FunctionType)
                            }) =>
                    {
                        *factory
                    }
                    _ => return Err("expected at most one private closure factory".into()),
                };
                if !descendants(arena, body).any(|id| {
                    matches!(
                        arena.node(id).kind,
                        K::ArrowFunction | K::FunctionExpression
                    )
                }) {
                    return Err("missing local or returned function".into());
                }
                std::slice::from_ref(f)
            }
            (Self::Closure, _) => return Err("expected closure and postcondition".into()),
            (Self::Consume | Self::AsyncQueue, [producer, f, post]) => {
                let iter = arena
                    .node(*producer)
                    .as_function_declaration()
                    .ok_or("expected async generator")?;
                if !iter.modifiers.is_some_and(|m|matches!(arena.node_array(m).nodes,[a] if arena.node(*a).kind == K::AsyncKeyword))
                    || iter.asterisk_token.is_none() || iter.body.is_none() || iter.type_parameters.is_some() {
                    return Err("expected private async generator".into());
                }
                if self == Self::AsyncQueue {
                    check_assertion(*f, *post, "responses", &[2])?;
                } else {
                    check_post(*f, *post, &[2])?;
                }
                std::slice::from_ref(f)
            }
            (Self::AsyncQueue, _) => {
                return Err("expected generator, queue builder and _responses contract".into())
            }
            (Self::Consume, _) => {
                return Err("expected producer, consumer and postcondition".into())
            }
            (_, [f, post, rest @ ..])
                if (self.postcondition().is_some() || returns)
                    && (rest.is_empty() || (self == Self::Loop && rest.len() == 1)) =>
            {
                let main = arena
                    .node(*f)
                    .as_function_declaration()
                    .ok_or("expected an exported function")?;
                let name = program::ident(arena, main.name)?;
                for &decl in std::iter::once(post).chain(rest) {
                    let spec = arena
                        .node(decl)
                        .as_function_declaration()
                        .ok_or("expected a contract function")?;
                    let invariant = decl != *post;
                    let suffix = if invariant {
                        "invariant"
                    } else if returns {
                        "returns"
                    } else if matches!(self, Self::Yields | Self::AsyncYields) {
                        "yields"
                    } else {
                        "ensures"
                    };
                    let expected = format!("{name}_{suffix}");
                    let params = arena
                        .node_array(spec.parameters.ok_or("missing contract parameters")?)
                        .nodes;
                    if program::ident(arena, spec.name)? != expected
                        || spec.modifiers.is_some()
                        || spec.asterisk_token.is_some()
                        || spec.type_parameters.is_some()
                        || spec.body.is_none()
                        || !(params.len() == 2 && !returns
                            || params.len() == 3 && (invariant || returns))
                        || arena.node(spec.r#type.ok_or("missing contract type")?).kind
                            != K::BooleanKeyword
                    {
                        return Err(format!(
                            "expected private {expected} with matching arity and boolean result"
                        )
                        .into());
                    }
                    for (index, &p) in params.iter().enumerate() {
                        let param = arena
                            .node(p)
                            .as_parameter()
                            .ok_or("missing contract parameter")?;
                        let ty = param.r#type.ok_or("missing parameter type")?;
                        let accepted = if self == Self::ForOf && index == 0 {
                            bigint_array(ty)
                        } else {
                            arena.node(ty).kind == K::BigIntKeyword
                        };
                        if param.modifiers.is_some()
                            || param.question_token.is_some()
                            || param.dot_dot_dot_token.is_some()
                            || param.initializer.is_some()
                            || !accepted
                        {
                            return Err(
                                format!("unexpected contract parameter in {expected}").into()
                            );
                        }
                        program::ident(arena, param.name)?;
                    }
                }
                if self == Self::ForOf {
                    let params = arena
                        .node_array(main.parameters.ok_or("missing parameters")?)
                        .nodes;
                    let [p] = params else {
                        return Err("expected one readonly bigint[] parameter".into());
                    };
                    let param = arena
                        .node(*p)
                        .as_parameter()
                        .ok_or("missing for-of parameter")?;
                    if !param.r#type.is_some_and(bigint_array)
                        || param.initializer.is_some()
                        || param.question_token.is_some()
                        || param.dot_dot_dot_token.is_some()
                    {
                        return Err("expected a required readonly bigint[] parameter".into());
                    }
                }
                if matches!(self, Self::Loop | Self::Destructure) {
                    let block = arena
                        .node(main.body.ok_or("missing function body")?)
                        .as_block()
                        .ok_or("expected a block")?;
                    let control_flow = arena
                        .node_array(block.statements.ok_or("missing statements")?)
                        .nodes
                        .iter()
                        .any(|stmt| {
                            matches!(
                                arena.node(*stmt).kind,
                                K::WhileStatement
                                    | K::ForStatement
                                    | K::DoStatement
                                    | K::LabeledStatement
                                    | K::SwitchStatement
                                    | K::TryStatement
                            )
                        });
                    if control_flow != (self == Self::Loop) {
                        return Err(format!("unexpected body for {}", self.label()).into());
                    }
                }
                std::slice::from_ref(f)
            }
            (
                Self::ArrayRead
                | Self::AsyncArrayFold
                | Self::AsyncArrayFind
                | Self::ArrayMethods
                | Self::ArraySearch
                | Self::ArrayIndexed
                | Self::ArrayRange
                | Self::ArraySplice
                | Self::ArrayStack
                | Self::ArraySort,
                [f, post],
            ) => {
                let main = arena
                    .node(*f)
                    .as_function_declaration()
                    .ok_or("missing array reader")?;
                let inputs = arena
                    .node_array(main.parameters.ok_or("missing parameters")?)
                    .nodes;
                let [xs, tail @ ..] = inputs else {
                    return Err("expected array input".into());
                };
                let extra = if self == Self::ArrayRead {
                    K::NumberKeyword
                } else {
                    K::BigIntKeyword
                };
                if matches!(
                    self,
                    Self::ArrayIndexed
                        | Self::ArrayStack
                        | Self::ArraySort
                        | Self::ArrayRange
                        | Self::ArraySplice
                ) {
                    let mode = descendants(arena, *f)
                        .find_map(|id| {
                            let a = arena.node(id).as_property_access_expression()?;
                            match program::ident(arena, a.name).ok()? {
                                "sort" | "toSorted" => Some(Self::ArraySort),
                                "reverse" | "toReversed" | "fill" | "copyWithin" => {
                                    Some(Self::ArrayRange)
                                }
                                "splice" | "toSpliced" => Some(Self::ArraySplice),
                                "push" | "pop" => Some(Self::ArrayStack),
                                _ => None,
                            }
                        })
                        .unwrap_or(Self::ArrayIndexed);
                    if mode != self {
                        return Err("expected the declared array operation".into());
                    }
                }
                if matches!(self, Self::AsyncArrayFold | Self::AsyncArrayFind) {
                    let method = if self == Self::AsyncArrayFind {
                        "find"
                    } else {
                        "reduce"
                    };
                    if !descendants(arena, *f).any(|id| {
                        arena
                            .node(id)
                            .as_for_of_statement()
                            .is_some_and(|s| s.await_modifier.is_some())
                    }) || !descendants(arena, *post).any(|id| {
                        arena
                            .node(id)
                            .as_call_expression()
                            .and_then(|c| c.expression)
                            .and_then(|e| arena.node(e).as_property_access_expression())
                            .is_some_and(|p| {
                                program::ident(arena, p.name).is_ok_and(|name| name == method)
                            })
                    }) {
                        return Err(format!(
                            "expected for-await over an array and a {method} contract"
                        )
                        .into());
                    }
                }
                if self == Self::ArrayMethods {
                    let body = arena
                        .node(main.body.ok_or("missing array method body")?)
                        .as_block()
                        .ok_or("missing array method block")?;
                    if !matches!(arena.node_array(body.statements.ok_or("missing return")?).nodes, [ret] if arena.node(*ret).kind == K::ReturnStatement)
                    {
                        return Err("expected array reduction return".into());
                    }
                }
                if !arena
                    .node(*xs)
                    .as_parameter()
                    .and_then(|p| p.r#type)
                    .is_some_and(bigint_array)
                    || !(tail.is_empty()
                        || matches!(tail, [i] if arena.node(*i).as_parameter().and_then(|p| p.r#type).is_some_and(|t| arena.node(t).kind == extra)))
                {
                    return Err("expected readonly bigint[] and an optional scalar input".into());
                }
                check_post(*f, *post, &[inputs.len() + 1])?;
                std::slice::from_ref(f)
            }
            (Self::Collections | Self::CollectionSpec, [shape, f, rest @ ..])
                if rest.len() == usize::from(self == Self::CollectionSpec)
                    && arena
                        .node(*shape)
                        .as_interface_declaration()
                        .is_some_and(|d| program::ident(arena, d.name) == Ok("Bag")) =>
            {
                if let [post] = rest {
                    check_post(*f, *post, &[2])?;
                }
                std::slice::from_ref(f)
            }
            (Self::PrototypeSpec, [shape, marker, f, post])
                if arena.node(*shape).kind == K::InterfaceDeclaration
                    && arena.node(*marker).kind == K::ClassDeclaration =>
            {
                check_post(*f, *post, &[10])?;
                std::slice::from_ref(f)
            }
            (Self::AssignSpec, [shape, f, post])
                if arena.node(*shape).kind == K::InterfaceDeclaration =>
            {
                let count = arena
                    .node(*f)
                    .as_function_declaration()
                    .and_then(|f| f.parameters)
                    .map(|p| arena.node_array(p).nodes.len())
                    .ok_or("expected assign parameters")?;
                check_post(*f, *post, &[count + 1])?;
                std::slice::from_ref(f)
            }
            (Self::ProxySpec, [shape, f, post])
                if arena.node(*shape).kind == K::InterfaceDeclaration =>
            {
                check_post(*f, *post, &[7])?;
                std::slice::from_ref(f)
            }
            (Self::Class | Self::ClassSpec, [base, child, f, rest @ ..])
                if rest.len() == usize::from(self == Self::ClassSpec)
                    && [base, child]
                        .into_iter()
                        .all(|x| arena.node(*x).kind == K::ClassDeclaration) =>
            {
                if let [post] = rest {
                    check_post(*f, *post, &[2, 5])?;
                }
                std::slice::from_ref(f)
            }
            (
                Self::Assign | Self::Define | Self::Delete | Self::Proxy | Self::ForIn,
                [shape, f],
            ) if arena.node(*shape).kind == K::InterfaceDeclaration => std::slice::from_ref(f),
            (Self::Prototype, [shape, functions @ ..])
                if !functions.is_empty() && arena.node(*shape).kind == K::InterfaceDeclaration =>
            {
                functions
            }
            (
                Self::Generator
                | Self::Delegate
                | Self::AsyncGenerator
                | Self::ForAwait
                | Self::Combinator,
                [_],
            ) => items,
            _ => return Err(format!("unexpected {} module declarations", self.label()).into()),
        };
        let mut names = Vec::with_capacity(funcs.len());
        for &func in funcs {
            let f = arena
                .node(func)
                .as_function_declaration()
                .ok_or("expected an exported function")?;
            let mods = arena
                .node_array(f.modifiers.ok_or("expected export")?)
                .nodes;
            let expected: &[_] = if matches!(
                self,
                Self::AsyncGenerator
                    | Self::Consume
                    | Self::AsyncYields
                    | Self::AsyncReturns
                    | Self::Async
                    | Self::AsyncSpec
                    | Self::Resources
                    | Self::AsyncChain
                    | Self::AsyncArrayFold
                    | Self::AsyncArrayFind
                    | Self::AsyncIteration
                    | Self::AsyncUsing
                    | Self::Disposable
                    | Self::ForAwait
            ) {
                &[K::ExportKeyword, K::AsyncKeyword]
            } else {
                &[K::ExportKeyword]
            };
            if !mods
                .iter()
                .map(|id| arena.node(*id).kind)
                .eq(expected.iter().copied())
                || f.asterisk_token.is_some()
                    != matches!(
                        self,
                        Self::Generator
                            | Self::Returns
                            | Self::AsyncReturns
                            | Self::Yields
                            | Self::AsyncYields
                            | Self::Delegate
                            | Self::AsyncGenerator
                    )
                || f.type_parameters.is_some()
                || f.body.is_none()
                || f.r#type.is_none()
            {
                return Err(format!("expected a typed {} function body", self.label()).into());
            }
            if matches!(self, Self::Async | Self::AsyncChain) {
                let chain = descendants(arena, f.body.ok_or("missing function body")?).any(|id| {
                    arena
                        .node(id)
                        .as_property_access_expression()
                        .is_some_and(|member| {
                            program::ident(arena, member.expression) == Ok("Promise")
                                && matches!(
                                    program::ident(arena, member.name),
                                    Ok("resolve" | "reject")
                                )
                        })
                });
                if chain != (self == Self::AsyncChain) {
                    return Err(format!("unexpected Promise chain for {}", self.label()).into());
                }
            }
            let params = arena
                .node_array(f.parameters.ok_or("missing parameters")?)
                .nodes;
            let count = params.len();
            if matches!(
                self,
                Self::Delegate
                    | Self::Generator
                    | Self::Yields
                    | Self::AsyncYields
                    | Self::Returns
                    | Self::AsyncReturns
            ) {
                let [p] = params else {
                    return Err("expected one generator parameter".into());
                };
                let param = arena
                    .node(*p)
                    .as_parameter()
                    .ok_or("invalid generator parameter")?;
                let ty = arena
                    .node(param.r#type.ok_or("missing generator parameter type")?)
                    .kind;
                if !matches!(
                    (self, ty),
                    (Self::Delegate, K::TypeReference)
                        | (
                            Self::Generator
                                | Self::Yields
                                | Self::AsyncYields
                                | Self::Returns
                                | Self::AsyncReturns,
                            K::BigIntKeyword
                        )
                ) {
                    return Err(format!("unexpected {} input type", self.label()).into());
                }
            }
            if matches!(
                self,
                Self::Assign | Self::Define | Self::Delete | Self::Prototype
            ) {
                // The same Cell / boolean signatures also occur with assign
                // and setPrototypeOf. Dispatch by syntax, never by raw text.
                let method = (|| {
                    let body = arena.node(f.body?).as_block()?;
                    let &[stmt] = arena.node_array(body.statements?).nodes else {
                        return None;
                    };
                    let expr = arena.node(stmt).as_return_statement()?.expression?;
                    if arena.node(expr).kind == K::DeleteExpression {
                        return Some("delete");
                    }
                    let call = arena.node(expr).as_call_expression()?;
                    let property = arena
                        .node(call.expression?)
                        .as_property_access_expression()?;
                    program::ident(arena, property.name).ok()
                })();
                if (method == Some("defineProperty")) != (self == Self::Define)
                    || matches!(method, Some("delete" | "deleteProperty")) != (self == Self::Delete)
                {
                    return Err(format!("unexpected operation for {}", self.label()).into());
                }
            }
            let result = arena.node(f.r#type.ok_or("missing result type")?).kind;
            let valid = match self {
                Self::AsyncQueue => {
                    count == 1
                        && result == K::ArrayType
                        && arena
                            .node(params[0])
                            .as_parameter()
                            .and_then(|p| p.r#type)
                            .is_some_and(|ty| arena.node(ty).kind == K::BigIntKeyword)
                }
                Self::Collections | Self::CollectionSpec => {
                    count == 1 && matches!(result, K::ArrayType | K::TypeReference)
                }
                Self::ArrayRead => matches!(result, K::NumberKeyword | K::UnionType),
                Self::RegExpIndex => {
                    result == K::NumberKeyword
                        && params
                            .iter()
                            .map(|p| {
                                arena
                                    .node(*p)
                                    .as_parameter()
                                    .and_then(|n| n.r#type)
                                    .map(|t| arena.node(t).kind)
                            })
                            .eq([Some(K::StringKeyword), Some(K::NumberKeyword)])
                }
                Self::RegExp | Self::RegExpPosition => {
                    let wanted = if self == Self::RegExpPosition {
                        K::NumberKeyword
                    } else {
                        K::BooleanKeyword
                    };
                    matches!(params,[p] if arena.node(*p).as_parameter().and_then(|n| n.r#type).is_some_and(|t|arena.node(t).kind == K::StringKeyword))
                        && result == wanted
                }
                Self::Enum | Self::Jsx | Self::Fluent | Self::Graph => {
                    count == 1 && result == K::BigIntKeyword
                }
                Self::Local => count <= 1 && result == K::BigIntKeyword,
                Self::AsyncArrayFold | Self::AsyncArrayFind => result == K::TypeReference,
                Self::ArrayMethods => result == K::BigIntKeyword,
                Self::ArraySearch => result == K::BooleanKeyword,
                Self::ArraySparse | Self::ArrayForEach => result == K::ArrayType,
                Self::ArraySort
                | Self::ArrayRange
                | Self::ArraySplice
                | Self::ArrayStack
                | Self::ArrayIndexed => f.r#type.is_some_and(bigint_array),
                Self::PrototypeSpec => count == 2 && result == K::BooleanKeyword,
                Self::Receiver | Self::Setter | Self::Visibility => {
                    result == K::TypeReference
                        && count == if self == Self::Receiver { 2 } else { 3 }
                        && params
                            .iter()
                            .zip([K::BigIntKeyword, K::BooleanKeyword, K::BooleanKeyword])
                            .all(|(id, kind)| {
                                arena
                                    .node(*id)
                                    .as_parameter()
                                    .and_then(|n| n.r#type)
                                    .is_some_and(|t| arena.node(t).kind == kind)
                            })
                }
                Self::Factory | Self::Resources => {
                    matches!(params, [p] if arena.node(*p).as_parameter().and_then(|n| n.r#type).is_some_and(|t| arena.node(t).kind == K::BigIntKeyword))
                        && result == K::TypeReference
                }
                Self::AssignSpec => (2..=3).contains(&count) && result == K::TypeReference,
                Self::Delete => (1..=2).contains(&count) && result == K::BooleanKeyword,
                Self::Define => {
                    (1..=3).contains(&count)
                        && matches!(result, K::BooleanKeyword | K::TypeReference)
                }
                Self::Proxy | Self::ProxySpec => count == 2 && result == K::BigIntKeyword,
                Self::Prototype => count == 2 && matches!(result, K::UnionType | K::BooleanKeyword),
                Self::Assign => count > 0 && result == K::TypeReference,
                Self::Script => count == 1 && matches!(result, K::BigIntKeyword | K::UnionType),
                Self::Blocks => result == K::BigIntKeyword,
                Self::AsyncSpec => result == K::TypeReference,
                Self::Class
                | Self::Computed
                | Self::Construct
                | Self::Decorators
                | Self::Constructor
                | Self::ClassSpec
                | Self::StaticSpec
                | Self::Closure
                | Self::Destructure
                | Self::Loop
                | Self::ForOf
                | Self::ForIn => count == 1 && result == K::BigIntKeyword,
                _ => count == 1 && result == K::TypeReference,
            };
            if !valid {
                return Err(format!("unexpected {} signature", self.label()).into());
            }
            let name = program::ident(arena, f.name)?.to_owned();
            if names.contains(&name) {
                return Err(format!("duplicate export {name}").into());
            }
            names.push(name);
        }
        Ok(names)
    }
}
