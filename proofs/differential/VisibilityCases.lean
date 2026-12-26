import ObjectVisibilityRead

/- The fixture probes the entire operation sequence, then performs
   independent property checks against targets mutated by has itself. -/
namespace VisibilityCases
open ECMA.Objects ECMA.Objects.Visibility

private def event : Event → String
  | .prototype 2 _ => "parent"
  | .define 2 _ _ => "define"
  | .call 6 _ _ => "prevent"
  | .call 7 _ _ => "has"
  | .call 8 _ _ => "delete"
  | .delete 2 _ => "removed"
  | _ => "unknown"

private def samples : List Int := [-(2^160), -1, 0, 1, 2^160]

private def execute (reading : Option File) (f : File) (x : Int) (close strict : Bool) :
    IO (Observation × String) := do
  let some out := runFile reading f.name x close strict (fun _ => {}) |
    throw (IO.userError "unsupported proxy operation")
  let some o := extract x close strict out | throw (IO.userError "unexpected observation")
  return (o, String.intercalate "," (out.events.map event))

private def response : Nat → Action Val
  | 0 => ret (.bool false)
  | 1 => ret (.bool true)
  | 2 => ret (.big 0)
  | 3 => ret (.big 1)
  | 4 => ret .undef
  | _ => abrupt (.thrown (.big 7))

private def trap (mode reply : Nat) : Hooks
  | 7, .ref 4, [.ref 2, _] => do
    if mode == 3 || mode == 4 then
      let _ ← ordinaryDelete 2 Classes.key
    if mode == 2 || mode == 4 then
      let _ ← ordinaryPreventExtensions 2
    response reply
  | _, _, _ => unsupported

private def has (cfg inherited : Bool) (mode reply : Nat) : IO Unit := do
  let p : Plan := ⟨1, if inherited then some 2 else none, cfg, ⟨none, some false, none⟩⟩
  let w : State := ⟨mode != 1, true⟩
  let s := p.world (fun _ => {}) w
  let d := Proxy.ordinary (trap mode reply) (· == 7) 2
  let active := if mode == 5 then Proxy.revoked else proxy
  let some out := active.has d 3 Classes.key s | throw (IO.userError "unsupported has trap")
  let value ← match out.result with
    | .ok b => pure (toString b)
    | .error (.error .typeError) => pure "TypeError"
    | .error (.thrown (.prim (.big 7))) => pure "thrown"
    | _ => throw (IO.userError "unexpected has exception")
  let state := out.heap 2
  let calls := out.events.countP (fun e => event e == "has")
  let some found := hasAlong out.heap Classes.key 3 (some 2) |
    throw (IO.userError "unexpected target prototype")
  let rest := s!"{(state.own Classes.key).isSome} {state.extensible} {found} {calls}"
  IO.println s!"has {cfg} {inherited} {mode} {reply} {value} {rest}"

private def showOpt [ToString α] (o : Option α) := (o.map toString).getD "undefined"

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
      for close in [false, true] do
        for strict in [false, true] do
          let (o, log) ← execute src f x close strict
          let actual ← execute dst f x close strict
          unless actual == (o, log) && o == f.program.observe x close strict do
            throw (IO.userError "unexpected proxy result")
          let control := String.intercalate " " ([o.stopped, o.before, o.removed, o.after].map showOpt)
          let state := s!"{o.own} {o.extensible} {showOpt o.value}"
          IO.println s!"{stem} {x} {close} {strict} {control} {state} {f.holds o} {log}"
  for cfg in [false, true] do
    for inherited in [false, true] do
      for mode in List.range 6 do
        for reply in List.range 6 do has cfg inherited mode reply

end VisibilityCases

def main := VisibilityCases.run
