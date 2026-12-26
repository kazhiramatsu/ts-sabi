import ObjectReceiverRead

/- Inspect the ordinary result and call sequence in both readers. A
   separate matrix exercises the generic [[GetPrototypeOf]] operation,
   including mutations between trap entry and return. -/
namespace ReceiverCases
open ECMA.Objects ECMA.Objects.Receiver

private def event : Event → String
  | .privateAdd 7 _ => "init"
  | .privateSet 7 _ _ => "write"
  | .call 10 _ _ => "get"
  | .call 4 (.ref 7) _ => "target"
  | .call 4 (.ref 9) _ => "proxy"
  | .call 11 _ _ => "parent"
  | .call 6 _ _ => "owns"
  | _ => "unknown"

private def samples : List Int :=
  [-(2^160), -2^130 - 1, 2^130 + 1, 2^160] ++
    (List.range 33).map (fun n => Int.ofNat n - 16)

private def execute (reading : Option File) (f : File) (x : Int) (through : Bool) :
    IO (Observation × String) := do
  let some out := runFile reading f.name x through (fun _ => {}) |
    throw (IO.userError "unsupported proxy read")
  let some o := extract x through out | throw (IO.userError "invalid result object")
  return (o, String.intercalate "," (out.events.map event))

private def prototypeName : Option Ref → String
  | some 21 => "original"
  | some 22 => "other"
  | some 7 => "target"
  | none => "null"
  | _ => "unknown"

private def answer : Nat → Val
  | 0 => .prim .null
  | 1 => .ref 21
  | 2 => .ref 22
  | 3 => .undef
  | 4 => .bool false
  | 5 => .ref 7
  | _ => .big 42

private def trap (mode response : Nat) : Hooks
  | 11, .ref 8, [.ref 7] => do
    if mode == 3 || mode == 4 then
      requireSet (ordinarySetPrototypeOf 2 7 (some 22))
    if mode == 2 || mode == 4 then
      fun s => ret () (put s 7 {s 7 with extensible := false})
    if mode == 6 then abrupt (.thrown (.big 7)) else ret (answer response)
  | _, _, _ => unsupported

private def prototype (mode response : Nat) : IO Unit := do
  let obj : Obj := {proto := some 21, extensible := mode != 1}
  let s := put (put (fun _ => {}) 7 obj) 8 (handler none .hidden)
  let p := if mode == 5 then Proxy.revoked else proxy
  let d := Proxy.ordinary (trap mode response) (· == 11) 2
  let some out := p.getPrototypeOf d s | throw (IO.userError "unsupported proxy prototype")
  let value ← match out.result with
    | .ok value => pure (prototypeName value)
    | .error (.error .typeError) => pure "TypeError"
    | .error (.thrown (.prim (.big 7))) => pure "thrown"
    | _ => throw (IO.userError "unexpected prototype exception")
  let state := out.heap 7
  let calls := out.events.countP (fun e => event e == "parent")
  IO.println s!"parent {mode} {response} {value} {prototypeName state.proto} {state.extensible} {calls}"

def run (stems : List String) : IO Unit := do
  if stems.isEmpty then throw (IO.userError "expected module paths")
  for stem in stems do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".mjs"))
    let src := readTS ts
    let dst := readJS js
    let some f := readPair ts js | throw (IO.userError ("unsupported module " ++ stem))
    IO.println s!"{stem} verify {f.verify}"
    for x in samples do
      for through in [false, true] do
        let (o, trace) ← execute src f x through
        let actual ← execute dst f x through
        unless actual == (o, trace) && o == f.program.observe x through do
          throw (IO.userError "unexpected proxy result")
        let value := (o.value.map toString).getD "undefined"
        let state := s!"{value} {o.target} {o.same} {o.owns}"
        IO.println s!"{stem} {x} {through} {state} {f.holds o} {trace}"
  for mode in List.range 7 do
    for response in List.range 7 do
      prototype mode response

end ReceiverCases

def main := ReceiverCases.run
