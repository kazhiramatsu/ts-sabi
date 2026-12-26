import DisposableStackContract

namespace ECMA.DisposableStacks.Tests
open Objects
open Resources (Hint)
open AsyncIteration.Model (observe logKey)
open AsyncIteration (xName logName eName)
open AsyncFunctions (Arithmetic)

private def fresh (mode : Hint) : Store Unit := put empty 10 ⟨mode,some []⟩
private def closed (mode : Hint) : Store Unit := put empty 10 ⟨mode,none⟩
private def always (_ : Ref) := true
private def code (_ : Ref) := ()

example : disposed (fresh .sync) .sync 10 = .ok false := rfl
example : disposed (fresh .sync) .async 10 = .error (.error .typeError) := rfl
example : disposed (fresh .async) .sync 10 = .error (.error .typeError) := rfl
example : disposed (fresh .sync) .sync 11 = .error (.error .typeError) := rfl
example : create (fresh .async) .async 10 = none := rfl
example : move (fresh .sync) .sync 10 10 = none := rfl
example : move (fresh .sync) .async 10 11 = some (.error (.error .typeError)) := rfl
example : move (closed .async) .async 10 11 = some (.error (.error .referenceError)) := rfl
example : beginDispose (closed .async) .async 10 = .ok (closed .async,[]) := rfl
example : defer (fresh .sync) .sync 10 always code .undef = .error (.error .typeError) := rfl
example : adopt (fresh .async) .async 10 (fun _ => false) code .undef (.ref 2) =
    .error (.error .typeError) := rfl
example : adopt (closed .sync) .sync 10 always code .undef .undef =
    .error (.error .referenceError) := rfl
example : defer (closed .async) .async 10 always code .undef =
    .error (.error .referenceError) := rfl

private def registration (mode : Hint) (v : Val) :=
  useResource (fresh mode) mode 10 Resources.symbols AsyncUsing.Model.lookup code v (fun _ => {})

example : (registration .sync (.prim .null)).map (·.result) =
    some (.ok (put (fresh .sync) 10 ⟨.sync,some []⟩,.prim .null)) := rfl
example : (registration .async .undef).map (·.result) =
    some (.ok (put (fresh .async) 10 ⟨.async,some [.empty]⟩,.undef)) := rfl
example : (registration .async (.big 3)).map (·.result) = some (.error (.error .typeError)) := rfl
example : (registration .sync (.ref 1)).map (·.result) = some (.error (.error .typeError)) := by rfl'
example : (useResource (closed .sync) .sync 10 Resources.symbols AsyncUsing.Model.lookup
    code (.big 3) (fun _ => {})).map (·.result) = some (.error (.error .referenceError)) := rfl

private def append (n : Int) : Arithmetic := .add (.mul (.var logName) (.big 10)) (.big n)
private def shift (n : Int) : Arithmetic := .add (.var xName) (.big n)
private def asyncStack : Program :=
  {initial := .big 0
   kind := .async
   resource := ⟨append 1,some (shift 1)⟩
   capture := shift 2
   adopted := ⟨append 2,some (.var valueName)⟩
   deferred := append 3
   both := ⟨false,.add (.add (.var logName) (.mul (.var AsyncUsing.newest) (.big 10)))
     (.var AsyncUsing.older)⟩
   single := ⟨false,.add (.var logName) (.var eName)⟩
   fallback := .var logName}
private def syncStack : Program := {asyncStack with kind := .sync}
private def fallback : Program :=
  {asyncStack with kind := .fallback,resource := ⟨append 1,none⟩,adopted := ⟨append 2,none⟩}

private def expected (x : Int) := 321+(x+1)*10+(x+2)
private def logEvents (x : Int) : List Objects.Event :=
  [.call 32 (.ref 31) [],.call 8 .undef [],.call 32 (.ref 31) [],.define 16 logKey (.big 3),
   .call 7 .undef [.big (x+2)],.define 16 logKey (.big 32),
   .call 5 (.ref 4) [],.define 16 logKey (.big 321)]

example : asyncStack.turns = 5 := rfl
example : syncStack.turns = 0 := rfl
example : fallback.turns = 6 := rfl
example (x : Int) : asyncStack.reply x = ⟨false,expected x⟩ := rfl
example (x : Int) : syncStack.reply x = ⟨false,expected x⟩ := rfl
example (x : Int) : fallback.reply x = ⟨false,321⟩ := rfl

example (x : Int) : (Model.execute asyncStack x 0).map observe =
    some (Model.waiting 0 (logEvents x |>.take 3) 3 0 (.ok .undef)) := by rfl'
example (x : Int) : (Model.execute asyncStack x 2).map observe =
    some (Model.waiting 32 (logEvents x |>.take 6) 4 3 (.error (.thrown (.big (x+2))))) := by rfl'
example (x : Int) : (Model.execute asyncStack x 4).map observe =
    some (Model.waiting 321 (logEvents x) 5 2 (.error (.thrown (.ref 6)))) := by rfl'
example (x : Int) : Model.completed asyncStack x =
    some ⟨some (.fulfilled (.big (expected x))),some 321,logEvents x,5,[]⟩ := by rfl'
example (x : Int) : Model.completed syncStack x =
    some ⟨some (.fulfilled (.big (expected x))),some 321,logEvents x,0,[]⟩ := by rfl'
example (x : Int) : Model.completed fallback x =
    some ⟨some (.fulfilled (.big 321)),some 321,logEvents x ++ [.call 32 (.ref 31) []],6,[]⟩ := by rfl'
example (x : Int) : (Model.execute asyncStack x 5).map (fun (_,t) => t.world.heap 6) =
    some (Resources.suppressedObject 2 (.big (x+1)) (.big (x+2))) := by rfl'
example (x : Int) : Model.execute syncStack x 1 = none := by rfl'
example (x : Int) : Model.execute asyncStack x 6 = none := by rfl'
example (x : Int) : Model.execute fallback x 7 = none := by rfl'

end ECMA.DisposableStacks.Tests
