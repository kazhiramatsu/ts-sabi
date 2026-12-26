import AsyncGeneratorTests
import AsyncGeneratorRead

/- The test host drains real promise jobs, then inspects each returned
   promise and its own iterator result properties. An unexpected job
   limit, tag, result value or unresolved promise fails the fixture. -/
namespace AsyncGeneratorCases
open ECMA.Objects ECMA.AsyncGenerators ECMA.AsyncGenerators.Tests
open ECMA.Generators (Request)
open ECMA.Promises (Host)

private def flush (host : Host) : Nat → State → Option State
  | 0, s => if s.world.jobs.isEmpty then some s else none
  | n+1, s => if s.world.jobs.isEmpty then some s else step host s >>= flush host n

private def value : Val → String
  | .prim (.big n) => toString n
  | .prim .undef => "undefined"
  | .prim .null => "null"
  | .prim (.bool b) => toString b
  | .prim (.sym 0) => "symbol"
  | .ref id => "ref" ++ toString id
  | _ => "unexpected"

private def observe (s : State) (p : Ref) : String :=
  match s.world.promises p with
  | some (.fulfilled (.ref result)) =>
    match (s.world.heap result).own valueKey, (s.world.heap result).own doneKey with
    | some {kind := .data v true, ..}, some {kind := .data (.prim (.bool done)) true, ..} =>
      (if done then "=" else "+") ++ value v
    | _, _ => "invalid wrapper"
  | some (.rejected (.thrown v)) => "!" ++ value v
  | _ => "missing"

private def trace (body : Body) (serial : Bool) (inputs : List Request)
    (host : Host := {}) (world : ECMA.Promises.State := {}) : Option String := do
  let mut s := start body 100 world
  let mut calls := []
  for input in inputs do
    let (p, t) ← send host input s
    calls := calls ++ [p]
    s ← if serial then flush host 32 t else some t
  s ← flush host 32 s
  _root_.guard (s.history.length == calls.length && s.phase.queue.isEmpty)
  return String.intercalate "," (s.history.map fun r =>
    toString (calls.idxOf r.entry.pair.promise) ++ observe s r.entry.pair.promise)

private def schedules : Nat → List String
  | 0 => [""]
  | n+1 => (schedules n).flatMap fun pre => ["N", "R", "T"].map (pre ++ ·)

private def request : Char → Request
  | 'N' => .next (.big 8)
  | 'R' => .return (.big 6)
  | _ => .throw (.big 9)

private def bodies : List (String × Body) :=
  [("echo", echo), ("recover", recover), ("protect", one.tryFinally two),
   ("replace", one.tryFinally (.raise failed)), ("fail", .raise failed),
   ("explicit", .ret (.big 11)), ("empty", .done)]

private def effect (s : Option State) : String :=
  if (s.bind fun t => (t.world.heap 6).proto) == some 7 then "changed" else "missing"

private def supplied : Char → Val → Request
  | 'N' => .next
  | 'R' => .return
  | _ => .throw

-- The function and all explicit waits must agree in the independently
-- decoded source and emission. The host passes both ordinary objects
-- and an already fulfilled promise as values to the generator.
private def compiled (args : List String) : IO Unit := do
  let [src, js] := args | throw (IO.userError "expected source and emission paths")
  let input := Source.letters (← IO.FS.readFile src)
  let output := Source.letters (← IO.FS.readFile js)
  let some file := readPair input output | throw (IO.userError "async generator pair rejected")
  unless file.name == Source.letters "stream" do throw (IO.userError "expected stream")
  let values : List Val := [.big 0, .big (-3), .undef, .bool false, .ref 4, .prim .null,
    .prim (.sym 0), .ref 5]
  let world : ECMA.Promises.State :=
    {promises := fun p => if p = 5 then some (.fulfilled (.big 123)) else none}
  for x in ([-7,0,2^100 + 3] : List Int) do
    let body := lower x .undef file.code
    for sent in values do
      let inputs := [.big 91, sent, .ref 6, .big (-73), .undef]
      for seq in schedules 5 do
        let calls := List.zipWith supplied seq.toList inputs
        let some result := trace body false calls {} world |
          throw (IO.userError "unsupported compiled schedule")
        IO.println (String.intercalate " " [toString x, value sent, seq, result])

def run (args : List String) : IO Unit := do
  let test := fun (name : String) (v : Option String) =>
    IO.println (name ++ " " ++ v.getD "missing")
  for (label, body) in bodies do
    for seq in schedules 4 do
      for serial in [false,true] do
        let key := label ++ "/" ++ seq ++ (if serial then "/serial" else "/queued")
        test key (trace body serial (seq.toList.map request))
  let bad := native (.rejected failed)
  let next := Request.next (.big 8)
  let ret := Request.return (.ref 4)
  for (label, host) in [("resolve", fulfill), ("reject", reject),
      ("throw", thenHost [.raise failed])] do
    test (label ++ "/initial") (trace echo false [ret,next,.throw (.big 9)] host thenable)
    test (label ++ "/yield") (trace yieldNative false [next,next] host thenable)
    test (label ++ "/completed") (trace .done false [next,ret,next] host thenable)
    test (label ++ "/inject") (trace recover false [next,ret,next] host thenable)
  for serial in [false,true] do
    let mode := if serial then "serial" else "queued"
    test ("native/" ++ mode) (trace recover serial [next,ret,next] {} bad)
  test "native/reject" (trace yieldNative false [next,next] {} bad)
  test "native/catch" (trace ((Body.ret (.ref 4)).tryCatch fun _ => two) false [next,next] {} bad)
  test "native/fulfill" (trace yieldNative false [next,next] {} (native (.fulfilled (.big 5))))
  test "getter/before" (some (effect (execute yieldNative [first] getterHost getterWorld)))
  test "getter/reject" (trace yieldNative false [next,next] getterHost getterWorld)
  test "getter/after" (some (effect (execute yieldNative [first,.job] getterHost getterWorld)))
  test "action/reject" (trace (.perform touchAndRaise (fun _ => .done)) false [next,next])

  compiled args

end AsyncGeneratorCases

def main := AsyncGeneratorCases.run
