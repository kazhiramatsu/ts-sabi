//! Early returns in a loop. The test sees the current element. A
//! successful return can also use the exact index, and the fallback
//! is outside both bindings.
use super::iteration::Header;
use super::{builtin_name, required, Locals, Loop, Lower, NodeId, Result, Signature, Sort, Term};

impl Lower<'_> {
    fn returned(&mut self, stmt: NodeId, env: &Locals, sort: Sort) -> Result<String> {
        let node = self.a.node(stmt);
        let ret = required(node.as_return_statement())?;
        let value = self.targeted(ret.expression, env, sort.runtime())?;
        Ok(self.restrict_labels(sort, value))
    }

    pub(super) fn search_loop(
        &mut self,
        sig: &Signature,
        env: &Locals,
        args: &str,
        iter: NodeId,
        last: NodeId,
    ) -> Result<(String, Loop)> {
        let a = self.a;
        let Header {
            item,
            array,
            statement,
            indexed,
        } = self.loop_header(iter)?;
        let (parameter, element) = sig
            .params
            .iter()
            .enumerate()
            .find_map(|(j, &(name, ty))| {
                if let Sort::Array(e) = ty {
                    if name == array {
                        return Some((j, e));
                    }
                }
                None
            })
            .ok_or("expected a search over an array parameter")?;
        if env.contains_key(item)
            || self.signatures.contains_key(item)
            || self.guards.contains_key(item)
            || builtin_name(item)
        {
            return Err(format!("shadowing {item} in array search"));
        }
        let body = required(a.node(statement).as_block())?;
        let &[line] = a.node_array(required(body.statements)?).nodes else {
            return Err("expected a single conditional return".into());
        };
        let branch = required(a.node(line).as_if_statement())?;
        if branch.else_statement.is_some() {
            return Err("unexpected else in array search".into());
        }
        let mut yes = required(branch.then_statement)?;
        if let Some(block) = a.node(yes).as_block() {
            let &[one] = a.node_array(required(block.statements)?).nodes else {
                return Err("expected a single return in array search".into());
            };
            yes = one;
        }
        let mut frame = env.clone();
        if indexed {
            frame.current = Some((array, item, element));
        } else {
            frame.insert(item, Term::ret(element.sort(), "item".into()));
        }
        let test = self.expr(branch.expression, &frame)?.condition()?;
        let mut selected = self.refine(branch.expression, &frame, true);
        if indexed {
            selected.insert(item, Term::ret(Sort::Number, "pos".into()));
            selected.current = frame.current;
        }
        let hit = self.returned(yes, &selected, sig.result)?;
        let miss = self.returned(last, env, sig.result)?;
        let id = sig.index;
        let ty = element.sort().lean();
        let result = sig.result.lean();
        let call = (0..sig.params.len())
            .map(|j| format!(" v{j}"))
            .collect::<String>();
        let p = format!("(test{id}{call})");
        let on_hit = format!("(hit{id}{call})");
        let on_miss = format!("(miss{id}{call})");
        let xs = format!("v{parameter}");
        let mut code = format!(
            "@[local simp] def test{id}{args} (item : {ty}) : Term Bool := {test}
@[local simp] def hit{id}{args} (pos : JSNumber) (item : {ty}) : Term ({result}) := {hit}
@[local simp] def miss{id}{args} : Term ({result}) := {miss}
@[local simp] def src{id}{args} : Term ({result}) :=
  Term.firstReturn {p} {on_hit} {on_miss} {xs}
@[local simp] def f{id}{args} := (src{id}{call}).out
theorem lower{id}{args} : (src{id}{call}).out = f{id}{call} := rfl\n"
        );
        let shape = if indexed {
            code.push_str(&format!(
                "def loopExec{id}{args} :=
  FirstLoop.run IndexLoop.number {xs} {p} {on_hit} {on_miss}
    ({xs}.length + 1) (IndexLoop.number.encode 0)
theorem loop_run{id}{args} (bound : {xs}.length < NativeArray.limit) :
    loopExec{id}{call} = some (src{id}{call}).execute :=
  FirstLoop.equivalent {xs} {p} {on_hit} {on_miss} bound\n"
            ));
            Loop::Counted(parameter)
        } else {
            let hit_at = format!("(fun i => hit{id}{call} (JSNumber.fromBig i))");
            code.push_str(&format!(
                "def loopExec{id}{args} :=
  some (Term.walk {p} {hit_at} {on_miss} 0 {xs})
theorem loop_run{id}{args} :
    loopExec{id}{call} = some (src{id}{call}).execute :=
  congrArg some (Term.walk_first {p} {hit_at} {on_miss} 0 {xs})\n"
            ));
            Loop::ForOf
        };
        Ok((code, shape))
    }
}
