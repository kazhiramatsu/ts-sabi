import GeneratorDelegateTests

/- Observe all individual replies, including delegated object identity,
   getter and method order, arguments and the final heap marker. -/
namespace DelegationCases
open ECMA.Objects ECMA.GeneratorDelegate ECMA.GeneratorDelegate.Tests
open ECMA.Generators (Request)

private def value : Val → String
  | .prim .undef => "_"
  | .prim (.big n) => toString n
  | _ => "unexpected"

private def abrupt : Abrupt → String
  | .error .typeError => "TypeError"
  | .thrown v => "!" ++ value v
  | _ => "unexpected"

private def reply : Reply → String
  | .ok (.shared x) => "s" ++ toString x
  | .ok (.ordinary it) => (if it.done then "=" else "+") ++ value it.value
  | .error e => abrupt e

private def event : Event → String
  | .call 31 (.ref 1) [] => "gI"
  | .call 32 (.ref 2) [] => "gN"
  | .call 33 (.ref 2) [] => "gR"
  | .call 34 (.ref 2) [] => "gT"
  | .call 35 (.ref x) [] => "d" ++ toString x
  | .call 36 (.ref x) [] => "v" ++ toString x
  | .call 41 (.ref 1) [] => "i()"
  | .call 42 (.ref 2) [v] => "n(" ++ value v ++ ")"
  | .call 43 (.ref 2) [] => "r()"
  | .call 43 (.ref 2) [v] => "r(" ++ value v ++ ")"
  | .call 44 (.ref 2) [v] => "t(" ++ value v ++ ")"
  | .prototype 3 (some 90) => "*"
  | _ => "unexpected"

private def effects (h : Heap) (events : List Event) : String :=
  String.intercalate "," (events.map event) ++ (if (h 3).proto == some 90 then " changed" else " clean")

private def request : Char → Request
  | 'N' => again
  | 'R' => finish
  | _ => fail

private def sequences : Nat → List String
  | 0 => [""]
  | n+1 => (sequences n).flatMap fun pre => ["N","R","T"].map (pre ++ ·)

private def modes : List Mode :=
  [.regular,.absent,.nullish,.noncallable,.getterError,.methodError,.primitive,
    .unfinished,.doneError,.valueError,.finished]

private def configs : List Config :=
  [({} : Config)] ++ ((modes.drop 1).take 6).map (fun m => {iterator := m}) ++
    (modes.drop 1).map (fun m => {next := m}) ++
    (modes.drop 1).map (fun m => {returning := m}) ++
    (modes.drop 1).map (fun m => {throwing := m}) ++
    (modes.drop 1).map (fun m => {throwing := .absent, returning := m}) ++
    [{throwing := .nullish,returning := .methodError},
     {throwing := .noncallable,returning := .methodError}]

def checks : IO Unit := do
  let all := sequences 4
  let opened := (sequences 3).map ("N" ++ ·)
  for (cfg,index) in configs.zipIdx do
    for (label,style,inputs) in [("basic",Style.basic,all), ("catch",.recover,opened),
        ("finally",.cleanup,opened)] do
      for seq in inputs do
        let qs := seq.toList.map request
        let some batch := run cfg qs style | throw (IO.userError "unsupported delegation")
        let results := String.intercalate "," (batch.replies.map reply)
        IO.println (label ++ "/" ++ toString index ++ "/" ++ seq ++ " " ++ results ++
          " " ++ effects batch.heap batch.events)
  for (mode,index) in modes.zipIdx do
    for throwing in [false,true] do
      let prior := if throwing then Except.error (.thrown (.big 9)) else .ok (.big 8)
      let some out := close mode prior | throw (IO.userError "unsupported iterator close")
      let outcome := match out.result with
        | .ok v => "=" ++ value v
        | .error e => abrupt e
      IO.println ("close/" ++ toString index ++ (if throwing then "/throw " else "/return ") ++
        outcome ++ " " ++ effects out.heap out.events)
  for kind in "NRT".toList do
    let some r := afterDelete (request kind) | throw (IO.userError "unsupported deletion")
    IO.println ("delete/" ++ String.singleton kind ++ " " ++ reply r)

end DelegationCases

def main : IO Unit := DelegationCases.checks
