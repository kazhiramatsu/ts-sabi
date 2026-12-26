import ObjectLocalRead

/- Directly execute each parsed TS/JS pair on fresh ordinary objects.
   The observed event list retains calls and visible object operations. -/
namespace LocalCases
open ECMA.Objects ECMA.Objects.Locals

private def action (body : Body) : Event → Option String
  | .define .. => some "assign"
  | .prototype _ none => some "null"
  | .prototype _ (some _) => some "parent"
  | .call 5 _ _ => some "trap"
  | .call 6 _ _ => match body with
    | .accessor _ => some "get"
    | _ => some "base"
  | .call 7 _ _ => match body with
    | .accessor _ => some "set"
    | _ => some "derived"
  | .call .. => some "unknown"
  | _ => none

private def inputs : List Int :=
  [-(2^160), -(2^130) - 3, 2^130 + 3, 2^160] ++
    (List.range 321).map (fun i => Int.ofNat i - 160)

private def evaluate (reading : Option File) (f : File) (x : Int) : IO (Int × String) := do
  let some out := runFile reading f.name (f.arg x) (fun _ => {}) |
    throw (IO.userError "unknown call")
  let .ok (.prim (.big v)) := out.result | throw (IO.userError "unexpected completion")
  pure (v, String.intercalate "," (out.events.filterMap (action f.body)))

def run (stems : List String) : IO Unit := do
  if stems.isEmpty then throw (IO.userError "expected module paths")
  for stem in stems do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".mjs"))
    let a := readTS ts
    let b := readJS js
    let some f := readPair ts js | throw (IO.userError ("unsupported pair " ++ stem))
    IO.println s!"{stem} verify {f.verify}"
    for x in (if f.input.isSome then inputs else [0]) do
      let (v, events) ← evaluate a f x
      let other ← evaluate b f x
      unless other == (v, events) do throw (IO.userError "TS/JS mismatch")
      unless v == (f.observe x).result do throw (IO.userError "bad prediction")
      let holds := f.holds ⟨x, v⟩
      IO.println s!"{stem} {x} {v} {holds} [{events}]"

end LocalCases

def main := LocalCases.run
