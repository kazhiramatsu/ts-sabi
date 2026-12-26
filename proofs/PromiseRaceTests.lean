import PromiseDeferredDispatch

namespace ECMA.PromiseRace.Tests
open Promises.Deferred (Signal Side Reply)
open PromiseChains (Stage)

private def success (x : Int) : Signal := ⟨.left,.fulfilled x⟩
private def failure (e : Int) : Signal := ⟨.right,.rejected e⟩
private def plusOne : Stage :=
  .action (.thenCall (some ⟨[121],.ret (.add (.var [121]) (.big 1))⟩) none)
private def recover : Stage :=
  .action (.catchCall (some ⟨[101],.ret (.var [101])⟩))
private def clean : Stage := .cleanup .empty
private def override : Stage := .cleanup (.body (.raise (.big 42)))
private def env : Effect.Store := fun _ => 0

example (x e : Int) : Execution env [failure e,success x] [] [plusOne,recover,clean]
    (.winner (x + 1)) := execution_iff.mpr rfl
example (x e : Int) : Execution env [failure e] [success x] [plusOne,recover,clean]
    (.winner e) := execution_iff.mpr rfl
example (x e : Int) : Execution env [] [failure e,success x] [plusOne,clean]
    (.rejection e) := execution_iff.mpr rfl
example (x e : Int) : Execution env [] [failure e,success x] [plusOne,override]
    (.rejection 42) := execution_iff.mpr rfl
example (x : Int) : Execution env [] [success x] [override,recover,plusOne]
    (.winner 43) := execution_iff.mpr rfl
example (stages : List Stage) : Execution env [] [] stages .pending := (pending_iff ..).mpr ⟨rfl,rfl⟩

-- The first reaction resolves the inner race, appending the first user
-- handler behind the losing input. Neither settlement is discarded.
example (x e : Int) :
    ((start env [] [failure e,success x] [plusOne,recover,clean]).bind
      (Promises.Combinators.Source.advance 1)).map (fun r => r.state.jobs) =
    some [job .left (.fulfilled x),
      .reaction (PromiseChains.reaction base plusOne.link) (Reply.rejected e).outcome] := by rfl'

example (x e : Int) :
    ((start env [] [failure e,success x] [plusOne,recover,clean]).bind
      (Promises.Combinators.Source.advance 2)).map (fun r => r.state.jobs) =
    some [.reaction (PromiseChains.reaction base plusOne.link) (Reply.rejected e).outcome] := by rfl'

example (x e : Int) :
    (run env [] [failure e,success x] [plusOne,recover,clean]).map Report.jobs = some 8 := by rfl'
example (x e : Int) :
    (run env [] [failure e,success x] [plusOne,override]).map Report.jobs = some 4 := by rfl'
example (x : Int) :
    (run env [] [success x] [clean,clean]).map Report.jobs = some 9 := by rfl'
example :
    (run env [] [] [plusOne,recover,override]).map Report.jobs = some 0 := by rfl'
example (x e : Int) :
    (run env [failure e,success x] [] [plusOne,recover,clean]).bind
      (fun t => observe [plusOne,recover,clean] t.final.world) = some (.winner (x+1)) := by rfl'

end ECMA.PromiseRace.Tests
