import ObjectProxyAssign

/- Object.assign with a single live or revoked proxy. Ref 0 denotes the
   proxy, 1 its target, 2 the handler, 3 the ordinary endpoint, 4 a
   prototype and 5 the array-like result of ownKeys. -/
namespace ECMA.Objects.ProxyAssignTests
open Proxy

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 4096

private def x := Key.str [120]
private def y := Key.sym 2
private def data (v : Val) : Descriptor := { kind := .data v true }
private def field (v : Val) : Obj := { props := [(x, data v)] }
private def trap (name : Key) (fn : Ref) : Obj := { props := [(name, data (.ref fn))] }
private def entries : Obj :=
  { props := [(x, data (.big 5)), (y, data (.big 6))] }
private def order : Obj :=
  { props := [(lengthKey, data (.prim (.num (.fromBig 2)))),
              (.index 0, data y.value), (.index 1, data x.value)] }

-- Ref 0 has no ordinary storage. A mistaken ordinary write there would
-- fail, even when the target is extensible.
private def heap (target handler endpoint : Obj) (parent : Obj := {}) : Heap
  | 0 => { extensible := false }
  | 1 => target
  | 2 => handler
  | 3 => endpoint
  | 4 => parent
  | 5 => order
  | _ => {}

private def hooks : Hooks
  | 7, self, _ => ret self
  | 8, _, _ => ret .undef
  | 9, _, _ => do
    commit 1 (field (.big 99)) (.define 1 x (.big 99))
    ret (.big 0)
  | 10, _, _ => ret (.ref 5)
  | 11, _, _ => ret (.big 44)
  | 12, _, _ => do
    commit 2 (trap Context.defineKey 7) (.define 2 Context.defineKey (.ref 7))
    ret .undef
  | _, _, _ => unsupported

private def ctx : Context := ⟨0, .live 1 2, hooks, (fun f => f ≥ 7), 3⟩
private def assignTo := objectAssign ctx.methods 0 [.ref 3]
private def assignFrom := objectAssign ctx.methods 3 [.ref 0]
private def src := field (.big 5)
private def fresh := heap {} {} src
private def updated := heap (target := {props := [(x, ⟨.data .undef true, false, false⟩)]}) {} src

-- The returned object is the proxy, but the new own data property is
-- on its target. Updating a writable property preserves both flags.
example : assignTo fresh =
    some ⟨put fresh 1 src, .ok (.ref 0), [.keys 3 [x], .inspect 3 x, .define 1 x (.big 5)]⟩ := by rfl'
example : assignTo updated =
    some ⟨put updated 1 {props := [(x, ⟨.data (.big 5) true, false, false⟩)]}, .ok (.ref 0),
      [.keys 3 [x], .inspect 3 x, .define 1 x (.big 5)]⟩ := by rfl'

private def inherited := heap {proto := some 4} {} src
  {props := [(x, {kind := .accessor none (some 8)})]}
private def accessor := heap {props := [(x, {kind := .accessor (some 7) none})]} {} {}

-- Accessors receive the proxy itself. The source getter returns its
-- receiver so its identity is observable in the copied data property.
example : assignTo inherited = some ⟨inherited, .ok (.ref 0),
    [.keys 3 [x], .inspect 3 x, .call 8 (.ref 0) [.big 5]]⟩ := by rfl'
example : assignFrom accessor = some ⟨put accessor 3 (field (.ref 0)), .ok (.ref 3),
    [.keys 0 [x], .inspect 0 x, .call 7 (.ref 0) [], .define 3 x (.ref 0)]⟩ := by rfl'

private def reordered := heap entries
  {props := [(ownKeysKey, data (.ref 10)), (getKey, data (.ref 11))]} {} {}
private def afterY := put reordered 3 {props := [(y, data (.big 44))]}
private def afterX := put afterY 3 {props := [(y, data (.big 44)), (x, data (.big 44))]}

example : assignFrom reordered = some ⟨afterX, .ok (.ref 3),
    [.call 10 (.ref 2) [.ref 1], .keys 0 [y, x],
     .inspect 0 y, .call 11 (.ref 2) [.ref 1, y.value, .ref 0], .define 3 y (.big 44),
     .inspect 0 x, .call 11 (.ref 2) [.ref 1, x.value, .ref 0], .define 3 x (.big 44)]⟩ := by rfl'

-- A falsy result becomes TypeError. The mutation inside the trap is
-- retained and no subsequent key or source is visited.
private def fails := heap {} (trap setKey 9) entries
example : objectAssign ctx.methods 0 [.ref 3, .ref 5] fails =
    some ⟨put fails 1 (field (.big 99)), .error (.error .typeError),
      [.keys 3 [x,y], .inspect 3 x, .call 9 (.ref 2) [.ref 1, x.value, .big 5, .ref 0],
       .define 1 x (.big 99)]⟩ := by rfl'

private def revokedCtx : Context := { ctx with slots := .revoked }
example : objectAssign revokedCtx.methods 3 [.ref 0] fresh =
    some ⟨fresh, .error (.error .typeError), []⟩ := by rfl'
example : objectAssign revokedCtx.methods 0 [.ref 3] fresh =
    some ⟨fresh, .error (.error .typeError), [.keys 3 [x], .inspect 3 x]⟩ := by rfl'

-- Unsupported descriptor traps never become silent forwarding. The
-- final case adds such a trap during the very lookup of "set".
example : assignTo (heap {} (trap Context.defineKey 7) src) = none := by rfl'
example : assignFrom (heap src (trap Context.descriptorKey 7) {}) = none := by rfl'
example : assignTo (heap {} {props := [(setKey, {kind := .accessor (some 12) none})]} src) =
    none := by rfl'

example : assignTo (heap {proto := some 0} {} src) = none := by rfl'
example : assignTo (heap {} {proto := some 0} src) = none := by rfl'
example : ({ctx with slots := .live 0 2} : Context).methods.get 0 x (.ref 0) fresh = none := by rfl'

end ECMA.Objects.ProxyAssignTests
