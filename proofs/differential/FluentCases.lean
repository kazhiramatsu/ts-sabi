import ObjectFluentRead

namespace FluentCases
open ECMA.Objects ECMA.Objects.Fluent

private def inputs : List Int := [-(2^180), -11, -1, 0, 1, 4, 9, 2^180]

private def event : Event → IO String
  | .privateAdd 10 name =>
    if name == brand then pure "init" else throw (IO.userError "unexpected initial private")
  | .privateSet 10 name (.prim (.big v)) =>
    if name == brand then pure s!"set({v})" else throw (IO.userError "unexpected private")
  | .call 6 (.ref 10) [.prim (.big v)] => pure s!"add({v})"
  | .call 7 (.ref 10) [] => pure "get"
  | .call 8 (.ref 10) [.prim (.big v)] => pure s!"twice({v})"
  | _ => throw (IO.userError "unexpected method or receiver")

private def evaluate (reading : Option File) (f : File) (x : Int) : IO String := do
  let some out := runFile reading f.name x (fun _ => {}) | throw (IO.userError "unsupported")
  let .ok (.prim (.big n)) := out.result | throw (IO.userError "unexpected result")
  let some (.field (.prim (.big stored))) := privateFind out.heap receiver brand |
    throw (IO.userError "missing field")
  unless stored == n && (f.observe x).result == n do throw (IO.userError "value mismatch")
  unless (out.heap receiver).proto == some derivedRefs.prototype &&
      (out.heap derivedRefs.prototype).proto == some baseRefs.prototype do
    throw (IO.userError "wrong prototype")
  let log := String.intercalate "|" (← out.events.mapM event)
  return s!"{n} {f.holds ⟨x,n⟩} {log}"

def run (stems : List String) : IO Unit := do
  if stems.isEmpty then throw (IO.userError "expected fluent modules")
  for stem in stems do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".mjs"))
    let some f := readPair ts js | throw (IO.userError ("unsupported pair " ++ stem))
    IO.println s!"{stem} verify {f.verify}"
    for x in inputs do
      let src ← evaluate (readTS ts) f x
      let dst ← evaluate (readJS js) f x
      unless src == dst do throw (IO.userError "TS/JS mismatch")
      IO.println s!"{stem} {x} {dst}"
  let some bad := call methods 6 (.ref 42) [.big 1] (fun _ => {}) |
    throw (IO.userError "missing invalid receiver")
  let .error (.error .typeError) := bad.result | throw (IO.userError "missing TypeError")
  IO.println "unbranded TypeError"

end FluentCases

def main := FluentCases.run
