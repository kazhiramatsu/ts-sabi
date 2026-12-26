//! Only model unshadowed native methods. Inline callbacks may capture the
//! surrounding values. In a specification they cannot call implementations.
use super::{ident, required, Element, Locals, Lower, NodeArena, NodeId, Result, Sort, Term};

fn inferred_parameter(a: &NodeArena, id: NodeId) -> Result<&'static str> {
    let p = required(a.node(id).as_parameter())?;
    if p.r#type.is_some()
        || p.modifiers.is_some()
        || p.question_token.is_some()
        || p.dot_dot_dot_token.is_some()
        || p.initializer.is_some()
    {
        return Err("expected a plain inferred callback parameter".into());
    }
    ident(a, p.name)
}

// Both callback syntaxes use the same eager traversal for map/filter
// and the same short-circuit traversal for the four query methods.
fn apply_callback(
    name: &str,
    receiver: &str,
    element: Element,
    parameters: &str,
    indexed: bool,
    callback: Term,
) -> Result<Term> {
    let method = |plain, with_index| if indexed { with_index } else { plain };
    let (op, result, body) = match name {
        "map" => (
            method("mapList", "mapIndexed"),
            Sort::Array(Element::from_sort(callback.0)?),
            callback.1,
        ),
        "filter" => (
            method("filterList", "filterIndexed"),
            Sort::Array(element),
            callback.condition()?,
        ),
        "every" => (
            method("every", "everyIndexed"),
            Sort::Bool,
            callback.condition()?,
        ),
        "some" => (
            method("someIn", "someIndexed"),
            Sort::Bool,
            callback.condition()?,
        ),
        "findIndex" => (
            method("findIndex", "findIndexWithIndex"),
            Sort::Number,
            callback.condition()?,
        ),
        "find" => (
            method("findItem", "findIndexed"),
            element.sort(),
            callback.condition()?,
        ),
        _ => return Err(format!("unsupported array method {name}")),
    };
    let term = format!("(Term.bind {receiver} (Term.{op} (fun {parameters} => {body})))");
    if name == "find" {
        Term::optional(result, term)
    } else {
        Ok(Term(result, term))
    }
}

impl Lower<'_> {
    // Enter a fresh lexical scope. A position has two uses in the term
    // language: a number expression and an exact array index. Keep both
    // views local to this callback, including in nested arrows.
    pub(super) fn in_callback<T>(
        &mut self,
        env: &Locals,
        parameters: &[(NodeId, Sort, &str)],
        position: Option<NodeId>,
        lower: impl FnOnce(&mut Self, &Locals) -> Result<T>,
    ) -> Result<(T, Option<String>)> {
        let mut scope = env.clone();
        let mut bind = |param, term| -> Result<_> {
            let name = inferred_parameter(self.a, param)?;
            if !self.unshadowed(&scope, name)
                || self.positions.contains_key(name)
                || scope
                    .current
                    .is_some_and(|(xs, i, _)| name == xs || name == i)
            {
                return Err(format!("unsupported shadowing of {name}"));
            }
            scope.insert(name, term);
            Ok(name)
        };
        for &(param, sort, local) in parameters {
            bind(param, Term::ret(sort, local.into()))?;
        }
        let Some(position) = position else {
            return Ok((lower(self, &scope)?, None));
        };
        let local = format!("pos{}", env.len());
        let name = bind(position, super::Position::term(&local))?;
        if super::builtin_name(name) {
            return Err(format!("unsupported shadowing of {name}"));
        }
        self.positions
            .insert(name, super::Position::new(local.clone()));
        let body = lower(self, &scope);
        self.positions.remove(name);
        Ok((body?, Some(local)))
    }

    // The callback receives the element. A named unary function in the
    // fragment cannot observe the extra index and array arguments.
    fn callback(&mut self, name: &str, env: &Locals, element: Element) -> Result<Term> {
        if name == "Boolean" && self.unshadowed(env, name) {
            let argument = Term::ret(element.sort(), "item".into());
            return Ok(Term(Sort::Bool, argument.condition()?));
        }
        let target = self
            .signatures
            .get(name)
            .ok_or_else(|| format!("expected a verified unary callback, found {name}"))?;
        if self.spec
            || env.contains_key(name)
            || target.spec
            || target.params.len() != 1
            || target.params[0].1 != element.sort()
        {
            return Err(format!("invalid callback {name}"));
        }
        self.calls.insert(target.index);
        Ok(Term(
            target.result.runtime(),
            format!("(src{} item)", target.index),
        ))
    }

    fn math(&mut self, name: &str, args: &[NodeId], env: &Locals) -> Result<Term> {
        if matches!(name, "min" | "max") {
            let high = name == "max";
            let mut items = args.iter().copied();
            let Some(first) = items.next() else {
                return Ok(Term::ret(Sort::Number, format!("(JSNumber.bound {high})")));
            };
            let mut value = self.expr(Some(first), env)?.expect(Sort::Number)?;
            // All arguments are evaluated, even after a NaN. Term.binary
            // sequences faults from left to right.
            for id in items {
                let next = self.expr(Some(id), env)?.expect(Sort::Number)?;
                value = format!("(Term.binary {value} {next} (JSNumber.extreme {high}))");
            }
            return Ok(Term(Sort::Number, value));
        }
        let &[arg] = args else {
            return Err(format!("Math.{name} requires a single number"));
        };
        let op = match name {
            "trunc" => "(JSNumber.toIntegral .trunc)",
            "round" => "(JSNumber.toIntegral .nearest)",
            "floor" => "(JSNumber.toIntegral .floor)",
            "ceil" => "(JSNumber.toIntegral .ceil)",
            "abs" => "JSNumber.absolute",
            "sign" => "JSNumber.signum",
            _ => return Err(format!("unsupported Math method {name}")),
        };
        let value = self.expr(Some(arg), env)?.expect(Sort::Number)?;
        Ok(Term(Sort::Number, format!("(Term.unary {value} {op})")))
    }

    pub(super) fn convert(&mut self, name: &str, arg: NodeId, env: &Locals) -> Result<Term> {
        use Sort::{Big, Number};
        // Native lengths fit exactly. Keep the Nat expression available
        // to induction, including the proof for arbitrary list prefixes.
        if name == "BigInt" {
            // Dense array positions are exact safe integers (IndexNumber.lean).
            if let Some(position) = ident(self.a, Some(arg)).ok().and_then(|i| self.position(i)) {
                return Ok(Term::ret(Big, format!("(Int.ofNat {position})")));
            }
            if let Some(seq) = self.length_of(Some(arg), env)? {
                return Ok(Term(
                    Big,
                    format!("(Term.unary {} (fun xs => Int.ofNat xs.length))", seq.1),
                ));
            }
        }
        let input = self.expr(Some(arg), env)?;
        match (name, input.0) {
            ("Number", Big) => Ok(Term(
                Number,
                format!("(Term.unary {} JSNumber.fromBig)", input.1),
            )),
            ("BigInt", Number) => Ok(Term(Big, format!("(Term.toBig {})", input.1))),
            ("Number", Number) | ("BigInt", Big) => Ok(input),
            _ => Err(format!("{name} requires a number or bigint argument")),
        }
    }

    fn membership_method(
        &mut self,
        receiver: Option<NodeId>,
        name: &str,
        args: &[NodeId],
        env: &Locals,
    ) -> Result<Term> {
        let input = self.expr(receiver, env)?;
        if input.0 == Sort::Text {
            return self.text_search(input, name, args, env);
        }
        let Sort::Array(element) = input.0 else {
            return Err(format!("{name} requires a readonly array"));
        };
        let (needle, from) = match *args {
            [needle] => (needle, None),
            [needle, start] => (needle, Some(start)),
            _ => return Err(format!("{name} requires a value and an optional fromIndex")),
        };
        let value = self.expr(Some(needle), env)?.expect(element.sort())?;
        // The two searches agree on all primitive values except NaN.
        // Record identity cannot be inferred from a structural payload.
        let (strict, includes) = match element {
            Element::Number => ("JSNumber.eq", "JSNumber.includes"),
            Element::Record(_) => return Err("record identity is unsupported".into()),
            _ => (
                "(fun x t => x == t)",
                "(fun xs t => xs.any (fun x => x == t))",
            ),
        };
        if let Some(start) = from {
            let offset = self.offset(Some(start), env, "(Offset.integer 0)")?;
            let (sort, op, equality) = if name == "includes" {
                (Sort::Bool, "includesFrom", includes)
            } else {
                (Sort::Number, "indexOfFrom", strict)
            };
            return Ok(Term(
                sort,
                format!("(Term.{op} {equality} {} {value} {offset})", input.1),
            ));
        }
        if name == "includes" {
            Ok(Term(
                Sort::Bool,
                format!("(Term.binary {} {value} {includes})", input.1),
            ))
        } else {
            Ok(Term(Sort::Number, format!(
                "(Term.bind {} (fun haystack => Term.bind {value} (fun needle => Term.findIndex (fun item => Term.ret ({strict} item needle)) haystack)))",
                input.1
            )))
        }
    }

    pub(super) fn method(&mut self, id: NodeId, env: &Locals) -> Result<Term> {
        let a = self.a;
        let call = required(a.node(id).as_call_expression())?;
        let method = required(
            a.node(required(call.expression)?)
                .as_property_access_expression(),
        )?;
        if call.question_dot_token.is_some()
            || call.type_arguments.is_some()
            || method.question_dot_token.is_some()
        {
            return Err("expected a direct method call".into());
        }
        let args = a.node_array(required(call.arguments)?).nodes;
        let method_name = ident(a, method.name)?;
        if matches!(method_name, "includes" | "indexOf") {
            return self.membership_method(method.expression, method_name, args, env);
        }
        if method_name == "concat" {
            return self.concat(method.expression, args, env);
        }
        if method_name == "lastIndexOf"
            || (args.len() == 2 && matches!(method_name, "startsWith" | "endsWith"))
        {
            let input = self.expr(method.expression, env)?;
            if input.0 != Sort::Text {
                return Err(format!("{method_name} requires a string receiver"));
            }
            return self.text_search(input, method_name, args, env);
        }
        if matches!(method_name, "charAt" | "charCodeAt" | "codePointAt") {
            let input = self.expr(method.expression, env)?;
            return self.text_unit(input, method_name, args, env);
        }
        if matches!(method_name, "slice" | "substring") {
            let input = self.expr(method.expression, env)?;
            return self.slice(input, method_name, args, env);
        }
        if ident(a, method.name) == Ok("reduce") {
            let &[callback, seed] = args else {
                return Err("reduce requires a callback and initial value".into());
            };
            let input = self.expr(method.expression, env)?;
            let Sort::Array(element) = input.0 else {
                return Err("expected a readonly array".into());
            };
            let (op, step, state, initial) = if a.node(callback).as_arrow_function().is_some() {
                let Term(state, initial) = self.expr(Some(seed), env)?;
                let acc = format!("acc{}", env.len());
                let item = format!("item{}", env.len());
                let (body, position) =
                    self.inline_reducer(callback, env, state, element, (&acc, &item))?;
                if let Some(i) = position {
                    (
                        "reduceIndexed",
                        format!("(fun {acc} {item} {i} => {body})"),
                        state,
                        initial,
                    )
                } else {
                    (
                        "reduce",
                        format!("(fun {acc} {item} => {body})"),
                        state,
                        initial,
                    )
                }
            } else {
                let (callee, state) = self.reducer(callback, env, element.sort())?;
                let initial = self.targeted(Some(seed), env, state)?;
                ("reduce", format!("src{callee}"), state, initial)
            };
            return Ok(Term(state, format!(
                "(Term.bind {} (fun values => Term.bind {initial} (fun start => Term.{op} {step} start values)))",
                input.1
            )));
        }
        if ident(a, method.expression) == Ok("Object")
            && ident(a, method.name) == Ok("is")
            && self.unshadowed(env, "Object")
        {
            let &[left, right] = args else {
                return Err("Object.is requires two primitive arguments".into());
            };
            let x = self.expr(Some(left), env)?;
            let y = self.expr(Some(right), env)?;
            if x.0 == Sort::Number && y.0 == Sort::Number {
                return Ok(Term(
                    Sort::Bool,
                    format!("(Term.binary {} {} JSNumber.same)", x.1, y.1),
                ));
            }
            return Ok(Term(
                Sort::Bool,
                format!(
                    "(Term.binary {} {} Value.identical)",
                    x.boxed()?,
                    y.boxed()?
                ),
            ));
        }
        if ident(a, method.expression) == Ok("Math") && self.unshadowed(env, "Math") {
            return self.math(ident(a, method.name)?, args, env);
        }
        let &[arg] = args else {
            return Err("expected a single method argument".into());
        };
        if ident(a, method.expression) == Ok("Number") && self.unshadowed(env, "Number") {
            let op = match ident(a, method.name)? {
                "isNaN" => "isNaN",
                "isFinite" => "isFinite",
                "isInteger" => "isInteger",
                "isSafeInteger" => "isSafeInteger",
                name => return Err(format!("unsupported Number method {name}")),
            };
            let value = self.expr(Some(arg), env)?.expect(Sort::Number)?;
            return Ok(Term(
                Sort::Bool,
                format!("(Term.unary {value} JSNumber.{op})"),
            ));
        }
        let input = self.expr(method.expression, env)?;
        if method_name == "at" {
            let position = self.expr(Some(arg), env)?.expect(Sort::Number)?;
            return match input.0 {
                Sort::Array(item) => Term::optional(
                    item.sort(),
                    format!(
                        "(Term.binary {} {position} (fun xs i => Offset.at? xs i.offset))",
                        input.1
                    ),
                ),
                Sort::Text => Term::text_at(input.1, position),
                _ => Err("at requires a string or readonly array".into()),
            };
        }
        if matches!(method_name, "startsWith" | "endsWith") && input.0 == Sort::Text {
            let receiver = input.1;
            let pattern = self.expr(Some(arg), env)?.expect(Sort::Text)?;
            return Ok(Term(
                Sort::Bool,
                format!("(Term.binary {receiver} {pattern} JSText.{method_name})"),
            ));
        }
        let Sort::Array(element) = input.0 else {
            return Err("expected a readonly array".into());
        };
        if !matches!(
            method_name,
            "map" | "filter" | "every" | "some" | "find" | "findIndex"
        ) {
            return Err(format!("unsupported array method {method_name}"));
        }
        let Some(arrow) = a.node(arg).as_arrow_function() else {
            let callback = self.callback(ident(a, Some(arg))?, env, element)?;
            return apply_callback(method_name, &input.1, element, "item", false, callback);
        };
        if arrow.modifiers.is_some() || arrow.type_parameters.is_some() || arrow.r#type.is_some() {
            return Err("expected an inferred callback arrow".into());
        }
        let params = a.node_array(required(arrow.parameters)?).nodes;
        let (param, position) = match *params {
            [p] => (p, None),
            [p, i] => (p, Some(i)),
            _ => return Err(format!("unsupported method or arity for {method_name}")),
        };
        let mut local = format!("q{}", env.len());
        let (body, index) = self.in_callback(
            env,
            &[(param, element.sort(), &local)],
            position,
            |lower, scope| lower.expr(arrow.body, scope),
        )?;
        if let Some(index) = index {
            local.push_str(&format!(" {index}"));
        }
        apply_callback(
            method_name,
            &input.1,
            element,
            &local,
            position.is_some(),
            body,
        )
    }
}
