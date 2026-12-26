import AsyncGeneratorYieldCounterexample

namespace ECMA.YieldCounterexampleTests
open Objects Source
open Generators.Yields (Defect)
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private def source (mode : String) (kind : String) (body : String) := letters
  ("export " ++ mode ++ "function* values(x: bigint): " ++ kind ++ "<bigint,bigint,bigint> {" ++
    body ++ "} function values_yields(x: bigint,value: bigint): boolean {return value === x;}")
private def emitted (mode : String) (body : String) := letters
  ("export " ++ mode ++ "function* values(x) {" ++ body ++
    "} function values_yields(x,value) {return value === x;}")
private def bad := "try { yield x; return x; } finally { yield x * x; yield x - 1n; }"
private def empty := "if (x) { yield x; } return x;"
private def invalid := "yield x; return x;"

namespace Sync
open Generators.Yields
private def ts := source "" "Generator"
private def js := emitted ""

example (h : Heap) : ¬ ProgramCorrect (ts bad) (js bad) ∧
    ∃ f rs, Counterexample (ts bad) (js bad) (-2) (.invalid 4) h f rs :=
  refute (by rfl') h
example (h : Heap) : ∃ f rs, Counterexample (ts empty) (js empty) 0 .empty h f rs :=
  (refute (ts := ts empty) (js := js empty) (x := 0) (d := .empty) (by rfl') h).2
example : diagnose (ts bad) (js bad) 0 = some (.invalid (-1)) := by rfl'
example : diagnose (ts empty) (js empty) (-1) = none := by rfl'
example : diagnose (ts bad) (js invalid) (-2) = none := by rfl'
example : check (ts bad) (js invalid) (-2) = none := by rfl'

end Sync

namespace Async
open AsyncGenerators AsyncGenerators.Yields
private def ts := source "async " "AsyncGenerator"
private def js := emitted "async "
private def cleanup := "try { yield await x; return x; } finally { yield await (x * x); }"

example : ¬ Yields.ProgramCorrect (ts cleanup) (js cleanup) ∧
    ∃ f t, Counterexample (ts cleanup) (js cleanup) (-2) (.invalid 4) f t :=
  refute (by rfl')
example : ∃ f t, Counterexample (ts empty) (js empty) 0 .empty f t :=
  (refute (ts := ts empty) (js := js empty) (x := 0) (d := .empty) (by rfl')).2
example : diagnose (ts bad) (js bad) 0 = some (.invalid (-1)) := by rfl'
example : diagnose (ts empty) (js empty) (-1) = none := by rfl'
example : diagnose (ts bad) (js invalid) (-2) = none := by rfl'
example : check (ts bad) (js invalid) (-2) = none := by rfl'

private def N : Command := .request (.next .undef)
private def T : Command := .request (.throw (.big 5))
private def history (steps : Nat) :=
  (Yields.runFile (Yields.readJS (js cleanup)) (letters "values") (-2)
    ([N,T,N] ++ List.replicate steps .job)).map fun t =>
    t.refs.map (observe (fun _ _ _ => unsupported) t.world)
private def item (n : Int) : Option Observation := some (.settled (.ok ⟨.big n,false⟩))

example : history 0 = some [some .pending,some .pending,some .pending] := by rfl'
example : history 2 = some [item (-2),some .pending,some .pending] := by rfl'
example : history 4 =
    some [item (-2),item 4,some (.settled (.error (.thrown (.big 5))))] := by rfl'
example : history 5 = none := by rfl'
example (hooks : Hooks) : observe hooks {} 1 = none := by rfl'
example (hooks : Hooks) : observe hooks { promises := fun _ => some (.fulfilled .undef) } 1 =
    none := by rfl'

end Async
end ECMA.YieldCounterexampleTests
