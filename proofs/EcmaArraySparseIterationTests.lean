import EcmaArraySparseShape

namespace ECMA.Arrays.Sparse.Iteration.Tests
open Primitive
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096

private def state : Receiver (List Value) := ⟨copy [1, 2, 3], []⟩

-- Shrink while handling the first element, then append at index 4.
-- The initial range is still 0,1,2. Only find-like methods visit holes.
private def mutate : Callback (List Value) := fun s x i =>
  let changed := if i.index? = some 0 then
    ((s.array.resize 1).state.write (.nat 4) (.big 9)).state else s.array
  ⟨⟨changed, x :: s.context⟩, .ok (.bool false)⟩

example : (run .forEach mutate state).calls = [0] := by rfl'
example : (run .map mutate state).calls = [0] := by rfl'
example : (run .filter mutate state).calls = [0] := by rfl'
example : (run .someIn mutate state).calls = [0] := by rfl'
example : (run (.find false) mutate state).calls = [0, 1, 2] := by rfl'
example : (run (.find false) mutate state).state.context = [.undef, .undef, .big 1] := by rfl'
example : (run (.find true) mutate state).state.context = [.big 1, .big 2, .big 3] := by rfl'

private def output (m : Method) (cb : Callback (List Value)) (s : Receiver (List Value)) :=
  match (run m cb s).result with
  | .ok (.array out) => some (out.length, out.has (.nat 0), out.has (.nat 1), out.get (.nat 1))
  | _ => none

example : output .map mutate state = some (3, true, false, .undef) := by rfl'
example : output .filter mutate state = some (0, false, false, .undef) := by rfl'

-- Fill a future hole, then remove each visited element. Filter must
-- retain the value read before the callback erased it.
private def fillAndDelete : Callback (List Value) := fun s x i =>
  let a := if i.index? = some 0 then (s.array.write (.nat 1) (.big 8)).state else s.array
  let b := (a.erase (.numeric i)).state
  ⟨⟨b, x :: s.context⟩, .ok (.big 1)⟩

private def hole : Receiver (List Value) := ⟨(state.array.erase (.nat 1)).state, []⟩

example : output .filter fillAndDelete hole = some (3, true, true, .big 8) := by rfl'
example : (run .forEach fillAndDelete hole).calls = [0, 1, 2] := by rfl'
example : (run .forEach fillAndDelete hole).state.context = [.big 3, .big 8, .big 1] := by rfl'
example : (run .someIn fillAndDelete hole).calls = [0] := by rfl'
example : (run (.find true) fillAndDelete hole).result = .ok (.scalar (.big 3)) := by rfl'

private def interrupt : Callback (List Value) := fun s x _ =>
  let out := (s.array.pin (.nat 1)).resize 0
  ⟨⟨out.state, x :: s.context⟩, match out.error with
    | none => .ok x
    | some e => .error e⟩

example : (run .map interrupt state).result = .error .typeError := by rfl'
example : (run .map interrupt state).calls = [0] := by rfl'
example : (run .map interrupt state).state.array.length = 2 := by rfl'
example : (run .map interrupt state).state.array.has (.nat 2) = false := by rfl'

end ECMA.Arrays.Sparse.Iteration.Tests
