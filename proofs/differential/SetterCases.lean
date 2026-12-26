import ObjectSetterRead

/- Observe assignment values, Reflect.set decisions, throw behavior,
   and the exact order of the setter's two writes. The final matrix
   independently mutates descriptors while the generic trap runs. -/
namespace SetterCases
open ECMA.Objects ECMA.Objects.Setter

private def event : Event → String
  | .privateAdd 7 _ => "init"
  | .privateSet 7 _ _ => "write"
  | .call 10 _ _ => "trap"
  | .call 5 (.ref 7) _ => "target"
  | .call 5 (.ref 9) _ => "proxy"
  | .define 11 _ _ => "audit"
  | .call 4 (.ref 7) _ => "read"
  | _ => "unknown"

private def samples : List Int :=
  [-(2^160), -(2^130) - 1, 2^130 + 1, 2^160] ++
    (List.range 17).map (fun n => Int.ofNat n - 8)

private def execute (reading : Option File) (f : File) (x : Int) (through strict : Bool) :
    IO (Observation × String) := do
  let some out := runFile reading f.name x through strict (fun _ => {}) |
    throw (IO.userError "unexpected unsupported set")
  let some o := extract x through strict out | throw (IO.userError "invalid result shape")
  return (o, String.intercalate "," (out.events.map event))

private def property : Nat → Option Descriptor
  | 0 => none
  | 1 => some ⟨.data (.big 1) false, false, false⟩
  | 2 => some ⟨.data (.big 2) false, false, false⟩
  | 3 => some ⟨.accessor (some 17) none, false, false⟩
  | 4 => some ⟨.accessor none (some 18), false, false⟩
  | 5 => some ⟨.data (.big 1) false, false, true⟩
  | _ => some ⟨.data (.big 1) true, false, false⟩

private def outcome : Nat → Action Val
  | 0 => ret (.bool false)
  | 1 => ret (.bool true)
  | 2 => ret (.big 0)
  | 3 => ret (.big 1)
  | 4 => ret .undef
  | 5 => ret (.ref 19)
  | _ => abrupt (.thrown (.big 7))

private def trap (mode answer : Nat) : Hooks
  | 10, .ref 8, [.ref 7, _, .prim (.big 2), .ref 9] => fun s =>
    let next := match property mode with
      | none => s
      | some d => put s 7 ((s 7).define Classes.key d)
    outcome answer next
  | _, _, _ => unsupported

private def desc : Option Descriptor → String
  | none => "absent"
  | some ⟨.data (.prim (.big n)) w, _, c⟩ => s!"{n}/{w}/{c}"
  | some ⟨.accessor (some _) none, _, _⟩ => "getter"
  | some ⟨.accessor none (some _), _, _⟩ => "setter"
  | _ => "unknown"

private def generic (mode answer : Nat) (strict : Bool) : IO Unit := do
  let s := put (fun _ => {}) 8 {props := [(Proxy.setKey, ⟨.data (.ref 10) true, true, true⟩)]}
  let d := Proxy.ordinary (trap mode answer) (· == 10) 2
  let op := Receiver.proxy.set d Classes.key (.big 2) Receiver.wrapper
  let some out := SetResult.finish strict (.big 2) op s | throw (IO.userError "unsupported trap")
  let value ← match out.result with
    | .ok (.prim (.big n)) => pure (toString n)
    | .ok (.prim (.bool b)) => pure (toString b)
    | .error (.error .typeError) => pure "TypeError"
    | .error (.thrown (.prim (.big 7))) => pure "thrown"
    | _ => throw (IO.userError "unexpected completion")
  let state := desc ((out.heap 7).own Classes.key)
  IO.println s!"trap {mode} {answer} {strict} {value} {state} {out.events.length}"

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
        for strict in [false, true] do
          let (o, trace) ← execute src f x through strict
          let actual ← execute dst f x through strict
          unless actual == (o, trace) && o == f.program.observe x through strict do
            throw (IO.userError "unexpected setter result")
          let assigned := (o.assigned.map toString).getD "undefined"
          let accepted := (o.accepted.map toString).getD "undefined"
          let localState := s!"{assigned} {accepted} {o.threw} {o.value} {o.attempts}"
          IO.println s!"{stem} {x} {through} {strict} {localState} {f.holds o} {trace}"
  for mode in List.range 7 do
    for answer in List.range 7 do
      for strict in [false, true] do generic mode answer strict

end SetterCases

def main := SetterCases.run
