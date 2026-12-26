import PromiseAdoptionRun

namespace ECMA.PromiseAdoption.Tests
open Objects
open Promises (Job PromiseEvent Outcome)
open PromiseChains (promise resolver onFulfilled onRejected)
set_option maxRecDepth 10000

private def x : Ident := [120]
private def y : Ident := [121]
private def z : Ident := [122]
private def scope (n : Int) := Effect.put (fun _ => 0) x n
private def ok (n : Int) : Outcome := .ok (.big n)
private def err (n : Int) : Outcome := .error (.thrown (.big n))

-- The inner handler uses the source input, outer argument and its own
-- argument. Throwing from it rejects the promise returned by .then.
private def nested : Stage :=
  ⟨false,some ⟨y,.adopted (.resolve (.add (.var y) (.big 1)))
    (some ⟨z,.raise (.add (.mul (.var z) (.var y)) (.var x))⟩)⟩,none⟩
private def adopt : Stage :=
  ⟨false,some ⟨y,.adopted (.reject (.var y)) none⟩,none⟩
private def recover : Stage :=
  ⟨true,none,some ⟨y,.adopted (.reject (.var y))
    (some ⟨z,.ret (.sub (.var z) (.var x))⟩)⟩⟩
private def both : Stage :=
  ⟨false,nested.ok,some ⟨y,.plain (.raise (.var x))⟩⟩

example (a b : Int) : nested.eval (scope a) (.success b) = .failure ((b+1)*b+a) := rfl
example (a b : Int) : nested.eval (scope a) (.failure b) = .failure b := rfl
example (a b : Int) : both.eval (scope a) (.failure b) = .failure a := rfl
example (a b : Int) : both.eval (scope a) (.success b) = .failure ((b+1)*b+a) := rfl
example (a b : Int) : adopt.eval (scope a) (.success b) = .failure b := rfl
example (a b : Int) : recover.eval (scope a) (.failure b) = .success (b-a) := rfl
example (a b : Int) : recover.eval (scope a) (.success b) = .success b := rfl
example (a b : Int) : count (scope a) (.success b) [nested] = 4 := rfl
example (a b : Int) : count (scope a) (.failure b) [nested] = 1 := rfl
example (a b : Int) : count (scope a) (.success b) [adopt,recover] = 7 := rfl
example (a b : Int) : count (scope a) (.failure b) [adopt,recover] = 5 := rfl
example (a b : Int) : count (scope a) (.success b) [nested,recover,adopt] = 11 := rfl

private def probe (a b : Int) := run (scope a) (.success b) [nested]
private def observed (a b : Int) : List Job :=
  [.reaction (.handlers (resolver 1) (some (onFulfilled 0)) none) (ok b),
   .reaction (.handlers (resolver 3) (some (onFulfilled 2)) none) (ok (b+1)),
   .thenable (promise 1) (promise 3) 0,
   .reaction (.adopt ⟨promise 1,4⟩) (err ((b+1)*b+a))]

private def events (a b : Int) : List PromiseEvent :=
  [.settle (promise 0) (ok b),.settle (promise 2) (ok (b+1)),
   .handler (onFulfilled 0) (ok b),.getThen (promise 3),
   .handler (onFulfilled 2) (ok (b+1)),.settle (promise 3) (err ((b+1)*b+a)),
   .callThen (promise 3) 0 ⟨promise 1,4⟩,
   .settle (promise 1) (err ((b+1)*b+a))]

example (a b : Int) : (probe a b).map Report.seen = some (observed a b) := by rfl'
example (a b : Int) : (probe a b).map (·.last.events) = some (events a b) := by rfl'
example (a b : Int) : (probe a b).map (·.last.jobs) = some [] := by rfl'
example (a b : Int) : (probe a b).map (·.last.next) = some 5 := by rfl'
example (a b : Int) : (probe a b).bind (·.last.cells 1) = some (promise 1,true) := by rfl'
example (a b : Int) : (probe a b).bind (·.last.cells 4) = some (promise 1,true) := by rfl'
example (a b : Int) : (probe a b).bind (·.last.promises (promise 1)) =
    some (.rejected (.thrown (.big ((b+1)*b+a)))) := by rfl'
example (a b : Int) : (probe a b).bind (·.last.promises (promise 3)) =
    some (.rejected (.thrown (.big ((b+1)*b+a)))) := by rfl'

private def skipped (a b : Int) := run (scope a) (.failure b) [nested]

example (a b : Int) : (skipped a b).map (·.last.events) =
    some [.settle (promise 0) (err b),.settle (promise 1) (err b)] := by rfl'
example (a b : Int) : (skipped a b).map (·.last.next) = some 2 := by rfl'
example (a b : Int) : (skipped a b).map (·.last.promises (promise 2)) = some none := by rfl'

-- Unexpected worlds are unsupported transitions, distinct from rejections.
example : runStage (scope 0) [nested.link] nested {} = none := rfl
example : runStage (scope 0) [nested.link] nested
    {jobs := [.reaction (.handlers (resolver 1) none none) (.ok .undef)]} = none := rfl
example : runStage (scope 0) [nested.link] nested
    {jobs := [.reaction (.resume 7) (ok 0)]} = none := rfl
example : argument (.error (.error .typeError)) = none := rfl

end ECMA.PromiseAdoption.Tests
