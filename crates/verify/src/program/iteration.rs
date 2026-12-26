//! A left fold over an immutable dense array. A step closed over just the
//! accumulator and element additionally admits the rule in Fold.lean.
mod captured;
mod counted;
use super::{ident, required, Locals, Lower, NodeArena, NodeId, Result, Signature, Sort, Term, K};
use tsc_types::NodeFlags;

/// An additional source theorem ties a loop to an operational execution.
/// Counted loops need the native length bound of the named parameter.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Loop {
    Counted(usize),
    While(usize),
    ForOf,
    Captured,
}

pub(super) struct Iteration {
    pub code: String,
    pub execution: Option<Loop>,
    pub closed: Option<Sort>,
}

pub(super) struct Header {
    pub item: &'static str,
    pub array: &'static str,
    pub statement: NodeId,
    pub indexed: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Element {
    Big,
    Bool,
    Text,
    Number,
    Record(usize),
}

impl Element {
    pub fn from_sort(sort: Sort) -> Result<Self> {
        match sort {
            Sort::Big => Ok(Self::Big),
            Sort::Bool => Ok(Self::Bool),
            Sort::Text => Ok(Self::Text),
            Sort::Number => Ok(Self::Number),
            Sort::Record(index) => Ok(Self::Record(index)),
            _ => Err("expected an array of scalars or records".into()),
        }
    }

    pub fn sort(self) -> Sort {
        match self {
            Self::Big => Sort::Big,
            Self::Bool => Sort::Bool,
            Self::Text => Sort::Text,
            Self::Number => Sort::Number,
            Self::Record(id) => Sort::Record(id),
        }
    }
}

pub(super) fn step_operand(
    a: &NodeArena,
    expression: NodeId,
) -> Result<Option<(&'static str, bool)>> {
    let node = a.node(expression);
    let Some((operator, operand)) = node
        .as_prefix_unary_expression()
        .map(|e| (e.operator, e.operand))
        .or_else(|| {
            node.as_postfix_unary_expression()
                .map(|e| (e.operator, e.operand))
        })
    else {
        return Ok(None);
    };
    if !matches!(operator, K::PlusPlusToken | K::MinusMinusToken) {
        return Ok(None);
    }
    Ok(Some((ident(a, operand)?, operator == K::PlusPlusToken)))
}

fn binding(a: &NodeArena, list: NodeId, flag: NodeFlags) -> Result<(&'static str, Option<NodeId>)> {
    let n = a.node(list);
    if n.flags & NodeFlags::BLOCK_SCOPED.bits() != flag.bits() {
        return Err("expected let accumulator and const iterator".into());
    }
    let declarations = required(n.as_variable_declaration_list())?;
    let &[item] = a.node_array(required(declarations.declarations)?).nodes else {
        return Err("expected one binding".into());
    };
    let decl = required(a.node(item).as_variable_declaration())?;
    if decl.exclamation_token.is_some() || decl.r#type.is_some() {
        return Err("expected inferred loop binding".into());
    }
    Ok((ident(a, decl.name)?, decl.initializer))
}

// A step that reads an outer parameter needs the full environment. A
// property name that also matches a parameter may send us down the more
// general path, which still verifies the complete source expression.
fn reads_parameter(a: &NodeArena, id: NodeId, env: &Locals) -> bool {
    reads_outer(a, id, env, None)
}

fn reads_outer(a: &NodeArena, id: NodeId, env: &Locals, current: Option<(&str, &str)>) -> bool {
    let mut pending = vec![id];
    while let Some(node) = pending.pop() {
        if let (Some((array, index)), Some(access)) =
            (current, a.node(node).as_element_access_expression())
        {
            if ident(a, access.expression) == Ok(array)
                && ident(a, access.argument_expression) == Ok(index)
            {
                continue;
            }
        }
        if ident(a, Some(node)).is_ok_and(|name| env.contains_key(name)) {
            return true;
        }
        tsc_syntax::for_each_child(a, a.node(node), |child| {
            pending.push(child);
            false
        });
    }
    false
}

impl Lower<'_> {
    pub(super) fn inline_reducer(
        &mut self,
        callback: NodeId,
        env: &Locals,
        state: Sort,
        element: Element,
        names: (&str, &str),
    ) -> Result<(String, Option<String>)> {
        let a = self.a;
        let arrow = required(a.node(callback).as_arrow_function())?;
        if arrow.modifiers.is_some() || arrow.type_parameters.is_some() || arrow.r#type.is_some() {
            return Err("expected an inferred reduce arrow".into());
        }
        Element::from_sort(state)?;
        let (acc, item, index) = match *a.node_array(required(arrow.parameters)?).nodes {
            [acc, item] => (acc, item, None),
            [acc, item, i] => (acc, item, Some(i)),
            _ => {
                return Err("reduce needs an accumulator, an element and an optional index".into())
            }
        };
        self.in_callback(
            env,
            &[(acc, state, names.0), (item, element.sort(), names.1)],
            index,
            |lower, scope| lower.targeted(arrow.body, scope, state),
        )
    }

    pub(super) fn reducer(
        &mut self,
        callback: NodeId,
        env: &Locals,
        element: Sort,
    ) -> Result<(usize, Sort)> {
        let name = ident(self.a, Some(callback))?;
        let target = self
            .signatures
            .get(name)
            .ok_or_else(|| format!("expected a declared reducer, found {name}"))?;
        let state = target.result;
        if env.contains_key(name)
            || self.spec
            || target.spec
            || !matches!(
                state,
                Sort::Big | Sort::Number | Sort::Bool | Sort::Text | Sort::Record(_)
            )
            || !target.params.iter().map(|p| p.1).eq([state, element])
        {
            return Err(format!("{name}: expected reducer (S, T) => S"));
        }
        self.calls.insert(target.index);
        Ok((target.index, state))
    }

    /// Recognize a whole-function reduce with a parameter or a closed
    /// expression for the initial state. This
    /// shape admits the same prefix induction rule as the for-of loop.
    pub(super) fn reduced_function(
        &mut self,
        sig: &Signature,
        env: &Locals,
    ) -> Result<Option<String>> {
        let (initial, state, array, element) = match *sig.params.as_slice() {
            [(initial, state), (array, Sort::Array(el))] => (Some(initial), state, array, el),
            [(array, Sort::Array(el))] => (None, sig.result, array, el),
            _ => return Ok(None),
        };
        if sig.spec || sig.result != state {
            return Ok(None);
        }
        let a = self.a;
        let expr = if let Some(block) = a.node(sig.body).as_block() {
            let &[stmt] = a.node_array(required(block.statements)?).nodes else {
                return Ok(None);
            };
            let Some(ret) = a.node(stmt).as_return_statement() else {
                return Ok(None);
            };
            required(ret.expression)?
        } else {
            sig.body
        };
        let Some(call) = a.node(expr).as_call_expression() else {
            return Ok(None);
        };
        let Some(method) = a
            .node(required(call.expression)?)
            .as_property_access_expression()
        else {
            return Ok(None);
        };
        if ident(a, method.name) != Ok("reduce") || ident(a, method.expression) != Ok(array) {
            return Ok(None);
        }
        let &[callback, seed] = a.node_array(required(call.arguments)?).nodes else {
            return Err("reduce requires a callback and initial value".into());
        };
        if initial.is_some_and(|name| ident(a, Some(seed)) != Ok(name)) {
            return Ok(None);
        }
        if call.question_dot_token.is_some()
            || method.question_dot_token.is_some()
            || call.type_arguments.is_some()
        {
            return Err("expected direct reduce without type arguments".into());
        }
        if initial.is_none() && reads_parameter(a, seed, env) {
            return Ok(None);
        }
        let step = if let Some(arrow) = a.node(callback).as_arrow_function() {
            if a.node_array(required(arrow.parameters)?).nodes.len() != 2
                || reads_parameter(a, required(arrow.body)?, env)
            {
                return Ok(None);
            }
            self.inline_reducer(callback, env, state, element, ("acc", "item"))?
                .0
        } else {
            let (callee, result) = self.reducer(callback, env, element.sort())?;
            if result != state {
                return Err("reduce state type mismatch".into());
            }
            format!("src{callee} acc item")
        };
        let st = state.lean();
        let ty = element.sort().lean();
        let mut code = step_def(sig.index, &st, &ty, &step);
        if initial.is_none() {
            self.check_captures(sig)?;
            let start = self.targeted(Some(seed), &Locals::new(), state)?;
            code.push_str(&seed_def(sig.index, &st, &start));
        }
        code.push_str(&fold_def(sig.index, &st, &ty, "reduce", initial.is_none()));
        Ok(Some(code))
    }

    // A closed initializer or a loop step must not resolve a captured
    // parameter as a function or a global builtin of the same name.
    fn check_captures(&self, sig: &Signature) -> Result<()> {
        for (name, _) in &sig.params {
            if self.signatures.contains_key(name)
                || self.guards.contains_key(name)
                || super::builtin_name(name)
            {
                return Err(format!("shadowing {name} in fold parameters"));
            }
        }
        Ok(())
    }

    // This loop form visits exactly the same elements, in the same order,
    // as for-of. The Lean proof checks the actual binary64 counter and
    // every indexed read against the fold used in the induction.
    fn counter_update(&self, id: NodeId, index: &str) -> Result<bool> {
        let a = self.a;
        let update = a.node(id);
        if let Some(post) = update.as_postfix_unary_expression() {
            return Ok(post.operator == K::PlusPlusToken && ident(a, post.operand)? == index);
        }
        if let Some(pre) = update.as_prefix_unary_expression() {
            return Ok(pre.operator == K::PlusPlusToken && ident(a, pre.operand)? == index);
        }
        let step = required(update.as_binary_expression())?;
        if ident(a, step.left)? != index {
            return Ok(false);
        }
        let value = required(step.right)?;
        match a.node(required(step.operator_token)?).kind {
            K::PlusEqualsToken => Ok(self.number_token(value)? == "1"),
            K::EqualsToken => {
                let sum = required(a.node(value).as_binary_expression())?;
                Ok(a.node(required(sum.operator_token)?).kind == K::PlusToken
                    && ident(a, sum.left)? == index
                    && self.number_token(required(sum.right)?)? == "1")
            }
            _ => Ok(false),
        }
    }

    pub(super) fn loop_header(&self, id: NodeId) -> Result<Header> {
        let a = self.a;
        if let Some(stmt) = a.node(id).as_for_of_statement() {
            let (item, init) = binding(a, required(stmt.initializer)?, NodeFlags::CONST)?;
            if stmt.await_modifier.is_some() || init.is_some() {
                return Err("expected synchronous iteration over the array parameter".into());
            }
            return Ok(Header {
                item,
                array: ident(a, stmt.expression)?,
                statement: required(stmt.statement)?,
                indexed: false,
            });
        }
        let stmt = required(a.node(id).as_for_statement())?;
        let (index, init) = binding(a, required(stmt.initializer)?, NodeFlags::LET)?;
        let (test, array) = self.loop_condition(required(stmt.condition)?)?;
        if self.number_token(required(init)?)? != "0"
            || test != index
            || !self.counter_update(required(stmt.incrementor)?, index)?
        {
            return Err(format!(
                "expected for (let {index} = 0; {index} < {array}.length; {index}++)"
            ));
        }
        Ok(Header {
            item: index,
            array,
            statement: required(stmt.statement)?,
            indexed: true,
        })
    }

    pub(super) fn update(
        &mut self,
        line: NodeId,
        acc: &str,
        state: Sort,
        locals: &Locals,
    ) -> Result<String> {
        let a = self.a;
        let stmt = required(a.node(line).as_expression_statement())?;
        let expression = required(stmt.expression)?;
        if let Some((target, up)) = step_operand(a, expression)? {
            if target != acc {
                return Err("unexpected update target".into());
            }
            return locals[acc].clone().step(up)?.expect(state);
        }
        let update = required(a.node(expression).as_binary_expression())?;
        if ident(a, update.left)? != acc {
            return Err("expected assignment to the accumulator".into());
        }
        let op = a.node(required(update.operator_token)?).kind;
        let body = if op == K::EqualsToken {
            self.targeted(update.right, locals, state)?
        } else {
            let right = self.expr(update.right, locals)?;
            let left = locals[acc].clone();
            let term = match op {
                K::PlusEqualsToken => left.binary(K::PlusToken, right),
                K::MinusEqualsToken => left.binary(K::MinusToken, right),
                K::AsteriskEqualsToken => left.binary(K::AsteriskToken, right),
                K::SlashEqualsToken => left.binary(K::SlashToken, right),
                K::PercentEqualsToken => left.binary(K::PercentToken, right),
                K::AmpersandEqualsToken => left.binary(K::AmpersandToken, right),
                K::BarEqualsToken => left.binary(K::BarToken, right),
                K::CaretEqualsToken => left.binary(K::CaretToken, right),
                K::LessThanLessThanEqualsToken => left.binary(K::LessThanLessThanToken, right),
                K::GreaterThanGreaterThanEqualsToken => {
                    left.binary(K::GreaterThanGreaterThanToken, right)
                }
                K::GreaterThanGreaterThanGreaterThanEqualsToken => {
                    left.binary(K::GreaterThanGreaterThanGreaterThanToken, right)
                }
                K::AsteriskAsteriskEqualsToken => left.binary(K::AsteriskAsteriskToken, right),
                K::QuestionQuestionEqualsToken => left.coalesce(right),
                K::AmpersandAmpersandEqualsToken if state == Sort::Bool => {
                    left.logical(true, right)
                }
                K::BarBarEqualsToken if state == Sort::Bool => left.logical(false, right),
                _ => return Err("unsupported accumulator update".into()),
            }?;
            term.expect(state)?
        };
        Ok(body)
    }

    fn loop_arm(
        &mut self,
        statement: NodeId,
        acc: &str,
        state: Sort,
        locals: &Locals,
        allow_continue: bool,
    ) -> Result<Option<String>> {
        let a = self.a;
        let line = if let Some(block) = a.node(statement).as_block() {
            let &[one] = a.node_array(required(block.statements)?).nodes else {
                return Err("expected one statement in loop branch".into());
            };
            one
        } else {
            statement
        };
        if let Some(skip) = a.node(line).as_continue_statement() {
            if !allow_continue {
                return Err("continue can bypass the while increment".into());
            }
            if skip.label.is_some() {
                return Err("expected an unlabeled continue".into());
            }
            return Ok(None);
        }
        self.update(line, acc, state, locals).map(Some)
    }

    // A skipped update preserves the current accumulator. Both branches
    // are checked, but only the chosen branch can produce a fault.
    fn loop_body(
        &mut self,
        lines: &[NodeId],
        sig: &Signature,
        acc: &'static str,
        state: Sort,
        locals: &Locals,
        allow_continue: bool,
    ) -> Result<String> {
        let (&line, rest) = lines.split_first().ok_or("missing loop update")?;
        let stmt = self.a.node(line);
        let Some(test) = stmt.as_if_statement() else {
            let (name, value) = if stmt.as_variable_statement().is_some() {
                let decl = self.local_decl(line, locals, false)?;
                let name = decl.name;
                let value = self.local_init(&decl, locals)?;
                if sig.params.iter().any(|(param, _)| *param == name) {
                    return Err(format!("shadowing {name} in fold"));
                }
                (name, value)
            } else {
                let update = self.update(line, acc, state, locals)?;
                if rest.is_empty() {
                    return Ok(update);
                }
                (acc, Term(state, update))
            };
            // Generate a fresh name even on consecutive writes to the same
            // variable. Captured consts keep their value at initialization.
            let slot = format!("local{}", lines.len());
            let mut inner = locals.clone();
            inner.insert(name, Term::ret(value.0, slot.clone()));
            let tail = self.loop_body(rest, sig, acc, state, &inner, allow_continue)?;
            return Ok(format!("(Term.bind {} (fun {slot} => {tail}))", value.1));
        };
        let condition = self.expr(test.expression, locals)?.condition()?;
        let yes = self.loop_arm(
            required(test.then_statement)?,
            acc,
            state,
            &self.refine(test.expression, locals, true),
            allow_continue,
        )?;
        let other = self.refine(test.expression, locals, false);
        let no = match (test.else_statement, rest) {
            (Some(stmt), []) => self.loop_arm(stmt, acc, state, &other, allow_continue)?,
            (None, []) => None,
            (None, tail) if yes.is_none() => {
                Some(self.loop_body(tail, sig, acc, state, &other, allow_continue)?)
            }
            _ => return Err("unexpected statements after loop branch".into()),
        };
        if yes.is_none() && no.is_none() {
            return Err("expected an accumulator assignment on some branch".into());
        }
        let keep = || locals[acc].1.clone();
        Ok(format!(
            "(Term.branch {condition} {} {})",
            yes.unwrap_or_else(keep),
            no.unwrap_or_else(keep)
        ))
    }

    pub(super) fn iteration(
        &mut self,
        sig: &Signature,
        env: &Locals,
        args: &str,
        lines: &[NodeId],
    ) -> Result<Iteration> {
        let a = self.a;
        // Only the false branches of the guards reach the initializer.
        let mut guards = Vec::new();
        let mut scope = env.clone();
        let mut lines = lines;
        while let Some((&line, tail)) = lines.split_first() {
            let Some(test) = a.node(line).as_if_statement() else {
                break;
            };
            if test.else_statement.is_some() {
                return Err("expected a returning guard before iteration".into());
            }
            let cond = self.expr(test.expression, &scope)?.condition()?;
            let yes = self.branch(
                required(test.then_statement)?,
                &self.refine(test.expression, &scope, true),
                sig.result.runtime(),
            )?;
            guards.push((cond, self.restrict_labels(sig.result, yes)));
            scope = self.refine(test.expression, &scope, false);
            lines = tail;
        }
        let env = &scope;
        let counted::Accumulator {
            name: acc,
            init,
            header,
            ret,
            is_while,
        } = self.accumulator(lines)?;
        let Header {
            item,
            array,
            statement,
            indexed,
        } = header;
        let (parameter, element) = sig
            .params
            .iter()
            .enumerate()
            .find_map(|(i, &(name, ty))| match ty {
                Sort::Array(e) if name == array => Some((i, e)),
                _ => None,
            })
            .ok_or("expected iteration over an array parameter")?;
        for name in [acc, item] {
            if self.signatures.contains_key(name)
                || self.guards.contains_key(name)
                || super::builtin_name(name)
                || env.contains_key(name)
                || acc == item
            {
                return Err(format!("shadowing {name} in fold"));
            }
        }
        self.check_captures(sig)?;
        let returned = required(a.node(ret).as_return_statement())?.expression;
        let returns_state = ident(a, returned) == Ok(acc);
        let seed = if returns_state {
            let sort = sig.result.runtime();
            Term(sort, self.targeted(Some(init), env, sort)?)
        } else {
            self.expr(Some(init), env)?
        };
        let state = seed.0;
        Element::from_sort(state)?;
        let loop_block = required(a.node(statement).as_block())?;
        let mut locals = env.clone();
        locals.insert(acc, Term::ret(state, "acc".into()));
        if indexed {
            locals.insert(item, super::Position::term("loopPos"));
            self.positions
                .insert(item, super::Position::new("loopPos".to_owned()));
            locals.current = Some((array, item, element));
        } else {
            locals.insert(item, Term::ret(element.sort(), "item".into()));
        }
        let lines = a.node_array(required(loop_block.statements)?).nodes;
        let updates = if is_while {
            self.while_updates(lines, item)?
        } else {
            lines
        };
        let body = self.loop_body(updates, sig, acc, state, &locals, !is_while);
        let observes_position = indexed && self.positions.remove(item).is_some_and(|p| p.read);
        let body = body?;

        // Prefix induction varies the accumulator and the array independently.
        // Use it only if the step cannot observe either original argument.
        let (inputs, actual) = if sig.spec {
            let (&result, params) = required(sig.params.split_last())?;
            (params, Some(result))
        } else {
            (sig.params.as_slice(), None)
        };
        let closed_seed = match inputs {
            [(xs, _)] => *xs == array && !reads_parameter(a, init, env),
            [(name, t), (xs, _)] => {
                *xs == array && *t == state && ident(a, Some(init)) == Ok(*name)
            }
            _ => false,
        };
        let same_result = match actual {
            Some((out, t)) => t == state && compares_state(a, returned, acc, out),
            None => returns_state && sig.result == state,
        };
        if is_while
            || !guards.is_empty()
            || observes_position
            || !closed_seed
            || !same_result
            || reads_outer(a, statement, env, indexed.then_some((array, item)))
        {
            let post = if !is_while && returns_state && sig.result == state {
                None
            } else {
                let mut last = env.clone();
                last.insert(acc, Term::ret(state, "finalState".into()));
                if is_while {
                    last.insert(item, Term::ret(Sort::Number, "finalIndex".into()));
                }
                let value = self.targeted(returned, &last, sig.result.runtime())?;
                Some(self.restrict_labels(sig.result, value))
            };
            return Ok(captured::emit(
                sig,
                args,
                captured::LoopBody {
                    parameter,
                    element,
                    execution: if is_while {
                        Loop::While(parameter)
                    } else if indexed {
                        Loop::Counted(parameter)
                    } else {
                        Loop::Captured
                    },
                    observes_position,
                    guards,
                    seed,
                    body,
                    post,
                },
            ));
        }
        let initialized = inputs.len() == 1;
        let id = sig.index;
        let ty = element.sort().lean();
        let st = state.lean();
        let mut code = step_def(id, &st, &ty, &body);
        if initialized {
            code.push_str(&seed_def(id, &st, &seed.1));
        }
        let seed = if !initialized {
            "(Term.ret s)".to_owned()
        } else {
            format!("srcSeed{id}")
        };
        if let Some((result, _)) = actual {
            // Reuse the expression checker, including its checks for
            // shadowed builtins, numeric === versus Object.is and effects.
            let comparison = self
                .expr(
                    returned,
                    &Locals::from([
                        (acc, Term::ret(state, "a".into())),
                        (result, Term::ret(state, "r".into())),
                    ]),
                )?
                .expect(Sort::Bool)?;
            let (args, call, source, output) = if !initialized {
                (
                    format!(" (s : {st})"),
                    " s",
                    format!("Term.fold srcStep{id} s xs"),
                    format!("Outcome.fold step{id} s xs"),
                )
            } else {
                (
                    String::new(),
                    "",
                    format!("Term.bind srcSeed{id} (fun s => Term.fold srcStep{id} s xs)"),
                    format!("Outcome.start seed{id} step{id} xs"),
                )
            };
            code.push_str(&format!("@[local simp] def same{id} (a r : {st}) : Bool :=
  ({comparison}).out.value
def src{id}{args} (xs : List ({ty})) (r : {st}) :=
  Term.bind ({source}) fun a => {comparison}
def f{id}{args} (xs : List ({ty})) (r : {st}) := Outcome.bind ({output}) fun a => Outcome.ret (same{id} a r)
@[local simp] theorem lower{id}{args} (xs : List ({ty})) (r : {st}) :
    (src{id}{call} xs r).out = f{id}{call} xs r := rfl\n"));
            if indexed {
                code.push_str(&format!(
                    "def loopExec{id}{args} (xs : List ({ty})) (r : {st}) :=
  IndexLoop.finish xs srcStep{id} {seed} (fun a => {comparison})
theorem loop_run{id}{args} (xs : List ({ty})) (r : {st}) (bound : xs.length < NativeArray.limit) :
    loopExec{id}{call} xs r = some (src{id}{call} xs r).execute :=
  IndexLoop.finish_fold xs srcStep{id} {seed} (fun a => {comparison}) bound\n"
                ));
            }
        } else {
            code.push_str(&fold_def(id, &st, &ty, "fold", initialized));
            if indexed {
                let (args, call) = if !initialized {
                    (format!(" (s : {st})"), " s")
                } else {
                    (String::new(), "")
                };
                code.push_str(&format!(
                    "def loopExec{id}{args} (xs : List ({ty})) :=
  IndexLoop.start xs srcStep{id} {seed}
theorem loop_run{id}{args} (xs : List ({ty})) (bound : xs.length < NativeArray.limit) :
    loopExec{id}{call} xs = some (src{id}{call} xs).execute :=
  IndexLoop.start_fold xs srcStep{id} {seed} bound\n"
                ));
            }
        }
        Ok(Iteration {
            code,
            execution: indexed.then_some(Loop::Counted(parameter)),
            closed: Some(state),
        })
    }
}

// The closed contract rule requires an equality between exactly the
// computed state and the proposed result. The expression checker then
// validates the method, types and operator semantics.
fn compares_state(a: &NodeArena, returned: Option<NodeId>, acc: &str, result: &str) -> bool {
    let Some(id) = returned else { return false };
    let node = a.node(id);
    let (left, right) = if let Some(eq) = node.as_binary_expression() {
        if !eq
            .operator_token
            .is_some_and(|op| a.node(op).kind == K::EqualsEqualsEqualsToken)
        {
            return false;
        }
        (eq.left, eq.right)
    } else if let Some(call) = node.as_call_expression() {
        let Some(method) = call
            .expression
            .and_then(|target| a.node(target).as_property_access_expression())
        else {
            return false;
        };
        if ident(a, method.expression) != Ok("Object") || ident(a, method.name) != Ok("is") {
            return false;
        }
        let Some(args) = call.arguments else {
            return false;
        };
        let &[left, right] = a.node_array(args).nodes else {
            return false;
        };
        (Some(left), Some(right))
    } else {
        return false;
    };
    let (Ok(x), Ok(y)) = (ident(a, left), ident(a, right)) else {
        return false;
    };
    (x == acc && y == result) || (x == result && y == acc)
}

fn step_def(id: usize, st: &str, ty: &str, body: &str) -> String {
    format!(
        "@[local simp] def srcStep{id} (acc : {st}) (item : {ty}) : Term ({st}) := {body}
@[local simp] def step{id} (acc : {st}) (item : {ty}) := (srcStep{id} acc item).out\n"
    )
}

fn seed_def(id: usize, st: &str, seed: &str) -> String {
    format!(
        "@[local simp] def srcSeed{id} : Term ({st}) := {seed}
@[local simp] def seed{id} := srcSeed{id}.out\n"
    )
}

fn fold_def(id: usize, st: &str, ty: &str, op: &str, initialized: bool) -> String {
    if initialized {
        return format!("def src{id} (xs : List ({ty})) := Term.bind srcSeed{id} (fun s => Term.{op} srcStep{id} s xs)
def f{id} (xs : List ({ty})) := Outcome.start seed{id} step{id} xs
@[local simp] theorem lower{id} (xs : List ({ty})) : (src{id} xs).out = f{id} xs := rfl
theorem append{id} (xs ys : List ({ty})) :
    (f{id} (xs ++ ys)).run =
      (f{id} xs).run.bind (fun next => (Outcome.fold step{id} next ys).run) :=
  Outcome.start_append seed{id} step{id} xs ys\n");
    }
    format!(
        "def src{id} (s : {st}) (xs : List ({ty})) := Term.{op} srcStep{id} s xs
def f{id} (s : {st}) (xs : List ({ty})) := Outcome.fold step{id} s xs
@[local simp] theorem lower{id} (s : {st}) (xs : List ({ty})) :
    (src{id} s xs).out = f{id} s xs := rfl
theorem append{id} (s : {st}) (xs ys : List ({ty})) :
    (f{id} s (xs ++ ys)).run =
      (f{id} s xs).run.bind (fun next => (f{id} next ys).run) :=
  Outcome.fold_append step{id} s xs ys\n"
    )
}
