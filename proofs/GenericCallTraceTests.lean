import GenericCallTraceMachine

namespace ECMA.GenericCalls.TraceTests
open Source (letters)
open Primitive (Value)

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private def ts := letters r#"export function through<T extends bigint>(x:T):T {return wrap(x);}
export function forged<T extends bigint>(x:T):T {return 1n as T;}
export function wrap<U extends bigint>(value:U):U {return forged(value);}
export function broad<A extends bigint>(a:A):bigint {return wrap(a);}"#
private def js := letters r#"export function through(x) {return wrap(x);}
export function forged(x) {return 1n;}
export function wrap(value) {return forged(value);}
export function broad(a) {return wrap(a);}"#

private theorem seen : (readPair ts js).isSome = true := by rfl'
private def file := (readPair ts js).get seen
private theorem pair : Corresponds ts js file :=
  readPair_iff.mp (Option.some_get seen).symm
private theorem connected : (Machine.attach file.scripts js).isSome = true := by rfl'
private def p := (Machine.attach file.scripts js).get connected
private theorem a : Machine.Attached ts js file p :=
  (Machine.attached_iff pair).mp (Option.some_get connected).symm

example : file.chain 0 = ["through", "wrap", "forged"].map letters := by rfl'
example : file.chain 1 = [letters "forged"] := by rfl'
example : file.chain 2 = ["wrap", "forged"].map letters := by rfl'
example : file.chain 3 = ["broad", "wrap", "forged"].map letters := by rfl'
example : file.chain 4 = [] := by rfl'

private def bad : Witness := ⟨.zeroBig, false, true, .big 1⟩
private theorem hit : file.verdicts[0]? = some (some bad) := by rfl'
private theorem good : file.verdicts[3]? = some none := by rfl'
private def first := (file.functions[0]?).get (by rfl')
private def last := (file.functions[3]?).get (by rfl')

example : (file.chain 0).Nodup :=
  (pair.parsed.traced (i := 0) (fn := first) (by rfl')).distinct
example : (file.chain 0).length ≤ file.count :=
  (pair.parsed.traced (i := 0) (fn := first) (by rfl')).bound
example : SourceTraceAt ts file 0 (.prim (.big 0)) (.prim (.big 1)) :=
  (pair.parsed.exposesAt hit).traced
example : PairedTraceAt ts js file 0 (.prim (.big 0)) (.prim (.big 1)) :=
  (pair.exposesAt hit).traced
example : Machine.TracedReplayAt ts js file p 0 bad :=
  a.traceReplaysAt hit ⟨.big 0, rfl⟩
example : Machine.History ts js file p 0 (.big 0) (.big 1) :=
  a.traced (pair.exposesAt hit).traced

-- An arbitrary bigint follows the same two calls. Its return is
-- permitted by the broader declaration, even when it differs from n.
example (n : Int) : ∃ y, Machine.History ts js file p 3 (.big n) y ∧
    last.result.Accepts (fun x => x = .prim (.big n)) (.prim y) := by
  apply a.traceReturnsAt (fn := last) (by rfl') good
  · rintro _ rfl
    exact (Assertions.Domain.holds_iff _ _).mp (by rfl')
  · rfl'

private def root := (p[0]?).get (by rfl')
private def target := (p[1]?).get (by rfl')
private def middle := (p[2]?).get (by rfl')

-- Each forwarding call contributes five small steps before its target
-- starts. The final literal contributes one step.
example (v : Value) : Machine.advance p 5 (start root [v]) = some (start middle [v]) := by rfl'
example (v : Value) : Machine.advance p 10 (start root [v]) = some (start target [v]) := by rfl'
example (v : Value) (n : Nat) : run p (n+10) (start root [v]) = run p n (start target [v]) :=
  Machine.advance_run (by rfl') _
example (v : Value) : run p 10 (start root [v]) = .outOfFuel := by rfl'
example (v : Value) : run p 11 (start root [v]) = .done (.ok (.big 1)) := by rfl'

end ECMA.GenericCalls.TraceTests
