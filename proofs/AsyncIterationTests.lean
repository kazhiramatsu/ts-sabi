import AsyncIterationExecution

namespace ECMA.AsyncIteration.Tests
open Objects
open AsyncFunctions (Arithmetic)
open Model

private def append (n : Int) : Arithmetic :=
  .add (.mul (.var logName) (.big 10)) (.big n)

private def sample : Program :=
  {initial := .big 0
   pull := .item (.add (.var xName) (.big 1))
   closing := .reject (.add (.var xName) (.big 5))
   acquireWrite := append 1
   nextWrite := append 2
   bodyWrite := append 3
   closeWrite := append 4
   transfer := .raise (.var yName)
   rethrow := true
   handler := .add (.var eName) (.var logName)
   fallback := .var logName}

private def ordinary : Program := {sample with closing := .done (.big 0)}
private def early : Transfer := .ret (.add (.var yName) (.var logName))
private def earlyReturn : Program := {sample with transfer := early}
private def breaking : Program := {ordinary with transfer := .leave}
private def skipped : Program := {ordinary with pull := .done (.var xName)}
private def rejectedNext : Program := {ordinary with pull := .reject (.var xName)}
private def recovered : Program := {sample with rethrow := false}
private def branching : Program :=
  {sample with transfer := .branch (.compare .lt (.var yName) (.big 0)) (.raise (.var yName)) early}

example (x : Int) : sample.reply x = ⟨true,x+1+1234⟩ := rfl
example (x : Int) : ordinary.reply x = ⟨true,x+1+1234⟩ := rfl
example (x : Int) : recovered.reply x = ⟨false,x+1+1234⟩ := rfl
example (x : Int) : earlyReturn.reply x = ⟨true,x+5+1234⟩ := rfl
example (x : Int) : ({ordinary with transfer := early} : Program).reply x = ⟨false,x+1+123⟩ := rfl
example (x : Int) : ({sample with transfer := .leave} : Program).reply x = ⟨true,x+5+1234⟩ := rfl
example (x : Int) : breaking.reply x = ⟨false,1234⟩ := rfl
example (x : Int) : skipped.reply x = ⟨false,12⟩ := rfl
example (x : Int) : rejectedNext.reply x = ⟨true,x+12⟩ := rfl
example : branching.reply (-2) = ⟨true,1233⟩ := by decide
example : branching.reply (-1) = ⟨true,1238⟩ := by decide
example : ({sample with pull := .done (.big 0)} : Program).handled = false := rfl
example : ({sample with pull := .reject (.big 0)} : Program).handled = false := rfl
example : rejectedNext.handled = true := rfl

private def startEvents : List Objects.Event :=
  [.call 20 (.ref 10) [],.define 16 logKey (.big 1),
   .call 21 (.ref 11) [],.define 16 logKey (.big 12)]

private def endEvents : List Objects.Event :=
  startEvents ++ [.define 16 logKey (.big 123),.call 22 (.ref 11) [],.define 16 logKey (.big 1234)]

example (x : Int) : (execute sample x 0).map observe =
    some ⟨some (.pending []),some 12,startEvents,1,[.reaction (.resume 0) (.ok (.ref 12))]⟩ := by
  rfl'
example (x : Int) : (execute sample x 1).map observe =
    some ⟨some (.pending []),some 1234,endEvents,2,
      [.reaction (.resume 1) (.error (.thrown (.big (x+5))))]⟩ := by rfl'
example (x : Int) : completed sample x =
    some ⟨some (.rejected (.thrown (.big (x+1+1234)))),some 1234,endEvents,2,[]⟩ := by
  rfl'
example (x : Int) : completed earlyReturn x =
    some ⟨some (.rejected (.thrown (.big (x+5+1234)))),some 1234,endEvents,2,[]⟩ := by
  rfl'
example (x : Int) : completed breaking x =
    some ⟨some (.fulfilled (.big 1234)),some 1234,endEvents,2,[]⟩ := by rfl'
example (x : Int) : completed skipped x =
    some ⟨some (.fulfilled (.big 12)),some 12,startEvents,1,[]⟩ := by rfl'
example (x : Int) : completed rejectedNext x =
    some ⟨some (.rejected (.thrown (.big (x+12)))),some 12,startEvents,1,[]⟩ := by rfl'

-- Exact turns. A scheduler asked to deliver an extra job has no step.
example (x : Int) : execute rejectedNext x 2 = none := by rfl'
example (x : Int) : execute sample x 3 = none := by rfl'
example (x : Int) : log (heap sample x) = some 0 := by rfl'
example (x : Int) : hooks sample x (.ref 101) (.ref 102) 21 (.ref 10) [] (heap sample x) = none := rfl
example (x : Int) : hooks sample x (.ref 101) (.ref 102) 22 (.ref 11) [.undef] (heap sample x) = none := rfl
example : write (·+1) (fun _ => {}) = none := rfl

end ECMA.AsyncIteration.Tests
