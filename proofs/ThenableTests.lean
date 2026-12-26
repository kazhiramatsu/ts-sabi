import ThenableLaws

namespace ECMA.Thenables.Tests
open Objects
open Promises (Host Resolver Outcome)

private def hostile : List Outcome :=
  [.error (.thrown (.big 99)),.ok (.ref 1),.ok (.ref Model.wrapper),.error (.error .typeError)]
private def locked := Model.created.mark Model.outer true
private def forbidden : Lookup := fun _ _ _ => unsupported
private def dispatch := Proxy.ordinary (fun _ _ _ => unsupported) (fun _ => false) 2
private def revoked := through .revoked (fun _ _ => dispatch)
private def failed : Lookup := fun pair s _ => do
  commit Model.logCell (Model.cell 41) (.define Model.logCell Model.logKey (.big 41))
  reenter {} pair s hostile
  abrupt (.thrown (.big 42))
private def observed (get : Lookup) (id : Ref) :=
  resolveVia {} get Model.outer id Model.created

example : attempts {} Model.outer hostile locked = some locked := by rfl'
example : reenter {} Model.outer locked hostile Model.initial =
    some ⟨Model.initial,.ok (),[]⟩ := by rfl'
example : reenter {} Model.outer Model.created hostile Model.initial = none := by rfl'
example : resolveVia {} forbidden Model.outer 5 locked = some locked := by rfl'
example : observed forbidden 5 = none := by rfl'
example : (observed forbidden 1).bind (fun s => s.promises 1) =
    some (.rejected (.error .typeError)) := by rfl'
example : (observed forbidden 1).map (fun s => s.events) =
    some [.settle 1 (.error (.error .typeError))] := by rfl'
example : (observed revoked 9).map (fun s => s.events) =
    some [.getThen 9,.settle 1 (.error (.error .typeError))] := by rfl'
example : (observed failed 9).map (fun s => s.events) = some [.getThen 9,
    .object (.define Model.logCell Model.logKey (.big 41)),.settle 1 (.error (.thrown (.big 42)))] :=
  by rfl'
example : (observed failed 9).bind (fun s => Model.log s.heap) = some 41 := by rfl'
example : (observed failed 9).bind (fun s => s.promises 1) =
    some (.rejected (.thrown (.big 42))) := by rfl'
example : (observed (fun _ _ _ => ret (.big 4)) 9).bind (fun s => s.promises 1) =
    some (.fulfilled (.ref 9)) := by rfl'
example : (observed (fun _ _ _ => ret .undef) 9).map (fun s => s.jobs) = some [] := by rfl'
example : (observed (fun _ _ _ => ret (.ref 0)) 9).map (fun s => s.jobs) =
    some [.thenable 1 9 0] := by rfl'

private def decimal (n : Int) : AsyncFunctions.Arithmetic :=
  .add (.mul (.var logName) (.big 10)) (.big n)
private def value : AsyncFunctions.Arithmetic := .add (.var xName) (.var logName)
private def box : Program := ⟨none,decimal 1,decimal 4,.callback (decimal 2) false value⟩
private def proxy : Program := {box with proxy := some (decimal 3)}
private def getterError : Program := {proxy with exit := .thrown value}
private def callbackError : Program := {proxy with exit := .callback (decimal 2) true value}

private def completed (p : Program) :=
  (Model.run p 5).map (fun (jobs,t) => (jobs.length,t.promises 1,t.promises 2,Model.log t.heap))

example : (Model.captured proxy 5).events = [
    .getThen 9,
    .object (.call 11 (.ref 8) [.ref 7,Promises.thenKey.value,.ref 9]),
    .object (.define 14 Model.logKey (.big 3)),.object (.call 17 .undef [.big 5]),
    .object (.call 10 (.ref 9) []),.object (.define 14 Model.logKey (.big 31)),
    .object (.call 17 .undef [.big 4]),.object (.call 16 .undef [.big 3])] := by rfl'
example : (Model.captured box 5).events = [
    .getThen 7,.object (.call 10 (.ref 7) []),.object (.define 14 Model.logKey (.big 1)),
    .object (.call 17 .undef [.big 4]),.object (.call 16 .undef [.big 3])] := by rfl'
example : (Model.captured proxy 5).promises 1 = some (.pending []) := by rfl'
example : (Model.captured proxy 5).cells 0 = some (1,true) := by rfl'
example : (Model.captured proxy 5).jobs = [.thenable 1 9 12] := by rfl'
example : (Model.captured getterError 5).jobs = [] := by rfl'
example : (Model.captured getterError 5).promises 1 = some (.rejected (.thrown (.big 36))) := by rfl'
example : (Model.execute proxy 5).bind (fun s => Model.log s.heap) = some 314 := by rfl'
example : (Model.execute proxy 5).bind (fun s => s.promises 1) =
    some (.pending [.handlers ⟨2,1⟩ (some 13) none]) := by rfl'
example : (Model.execute proxy 5).map (fun s => s.jobs) = some [.thenable 1 9 12] := by rfl'
example : (Model.execute getterError 5).map (fun s => s.jobs) = some [
    .reaction (.handlers ⟨2,1⟩ (some 13) none) (.error (.thrown (.big 36)))] := by rfl'
example : completed box =
    some (2,some (.fulfilled (.big 147)),some (.fulfilled (.big 147)),some 142) := by rfl'
example : completed proxy =
    some (2,some (.fulfilled (.big 3147)),some (.fulfilled (.big 3147)),some 3142) := by rfl'
example : completed getterError = some (1,some (.rejected (.thrown (.big 36))),
    some (.rejected (.thrown (.big 36))),some 314) := by rfl'
example : completed callbackError = some (2,some (.rejected (.thrown (.big 3147))),
    some (.rejected (.thrown (.big 3147))),some 3142) := by rfl'
example : (Model.run proxy 5).bind (fun (_,t) => t.cells 2) = some (1,true) := by rfl'
example : (Model.run getterError 5).bind (fun (_,t) => t.cells 2) = none := by rfl'
example : (Model.run callbackError 5).bind (fun (_,t) => t.cells 2) = some (1,true) := by rfl'
example : (Model.run proxy 5).bind (fun (_,t) => t.cells 0) = some (1,true) := by rfl'
example : (Model.run proxy 5).map (fun (_,t) => t.jobs) = some [] := by rfl'

end ECMA.Thenables.Tests
