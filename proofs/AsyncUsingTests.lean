import AsyncUsingLaws

namespace ECMA.AsyncUsing.Tests
open Objects
open AsyncFunctions (Arithmetic)
open AsyncIteration (xName logName eName)
open AsyncIteration.Model (observe logKey)
open Model
set_option maxRecDepth 21000

private def append (n : Int) : Arithmetic :=
  .add (.mul (.var logName) (.big 10)) (.big n)

private def shift (n : Int) : Arithmetic := .add (.var xName) (.big n)

private def triple : Program :=
  {initial := .big 0
   kind := .async
   resource := ⟨append 4,some (shift 11)⟩
   closing := .reject (shift 13)
   acquireWrite := append 1
   nextWrite := append 2
   closeWrite := append 5
   bodyWrite := append 3
   transfer := .raise (shift 7)
   both := ⟨false,.add (.add (.var logName) (.mul (.var newest) (.big 10))) (.var older)⟩
   single := ⟨false,.add (.var logName) (.var eName)⟩
   fallback := .var logName}

private def fallbackMethod : Program := {triple with kind := .fallback}
private def sync : Program := {triple with kind := .sync}
private def successful : Program :=
  {triple with resource := ⟨append 4,none⟩,closing := .done (.big 0),transfer := .leave}
private def expected (x : Int) := 12345 + (x + 11) * 10 + (x + 7)

example : triple.turns = 3 := rfl
example : fallbackMethod.turns = 3 := rfl
example : sync.turns = 2 := rfl
example (x : Int) : triple.reply x = ⟨false,expected x⟩ := rfl
example (x : Int) : sync.reply x = ⟨false,expected x⟩ := rfl
example (x : Int) : fallbackMethod.reply x = ⟨false,expected x⟩ := rfl
example (x : Int) : successful.reply x = ⟨false,12345⟩ := rfl
example (x : Int) : ({successful with transfer := .ret (.var logName)} : Program).reply x =
    ⟨false,123⟩ := rfl
example (x : Int) : ({successful with closing := .reject (shift 13)} : Program).reply x =
    ⟨false,12345 + (x+13)⟩ := rfl
example (x : Int) : ({triple with transfer := .leave} : Program).reply x = ⟨false,12345 + (x+11)⟩ := rfl
example (x : Int) : ({triple with transfer := .ret (.var xName)} : Program).reply x =
    ⟨false,12345 + (x+11)⟩ := rfl
example (x : Int) : ({triple with resource := ⟨append 4,none⟩} : Program).reply x =
    ⟨false,12345 + (x+7)⟩ := rfl
example (x : Int) : Resources.errors (triple.cleanup x).out = [error (x+11),error (x+7)] := rfl
example (x : Int) : Resources.errors (sync.cleanup x).out = [error (x+11),error (x+7)] := rfl
example (x : Int) : Resources.errors (fallbackMethod.cleanup x).out = [error (x+11),error (x+7)] := rfl

private def trace : List Objects.Event :=
  [.call 20 (.ref 10) [],.define 16 logKey (.big 1),.call 21 (.ref 11) [],
   .define 16 logKey (.big 12),.define 16 logKey (.big 123),
   .call 5 (.ref 4) [],.define 16 logKey (.big 1234),.call 22 (.ref 11) [],
   .define 16 logKey (.big 12345)]

example (x : Int) : (execute triple x 1).map observe =
    some ⟨some (.pending []),some 1234,trace.take 7,2,
      [.reaction (.resume 1) (.error (error (x+11)))]⟩ := by rfl'
example (x : Int) : (execute fallbackMethod x 1).map observe =
    some ⟨some (.pending []),some 1234,trace.take 7,2,
      [.reaction (.resume 1) (.error (error (x+11)))]⟩ := by rfl'
example (x : Int) : (execute sync x 1).map observe =
    some ⟨some (.pending []),some 12345,trace,2,
      [.reaction (.resume 1) (.error (error (x+13)))]⟩ := by rfl'
example (x : Int) : (execute triple x 2).map observe =
    some ⟨some (.pending []),some 12345,trace,3,
      [.reaction (.resume 2) (.error (error (x+13)))]⟩ := by rfl'
example (x : Int) : completed triple x =
    some ⟨some (.fulfilled (.big (expected x))),some 12345,trace,3,[]⟩ := by rfl'
example (x : Int) : completed sync x =
    some ⟨some (.fulfilled (.big (expected x))),some 12345,trace,2,[]⟩ := by rfl'
example (x : Int) : (execute triple x 3).map (fun (_,t) => t.world.heap 6) =
    some (Resources.suppressedObject 2 (.big (x+11)) (.big (x+7))) := by rfl'
example (x : Int) : (execute successful x 3).map (fun (_,t) => t.world.heap 6) = some {} := by rfl'
example (x : Int) : execute triple x 4 = none := by rfl'
example (x : Int) : execute sync x 3 = none := by rfl'
example (x : Int) : acquire triple (.ref 4) (heap fallbackMethod x) = none := by rfl'
example (x : Int) : disposeHooks triple x 5 (.ref 11) [] (heap triple x) = none := rfl

end ECMA.AsyncUsing.Tests
