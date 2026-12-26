import ObjectConstructorRead

/- Initialization order is part of the comparison, including the
   unfinished object when an override fails in the base constructor. -/
namespace ConstructorCases
open ECMA.Objects ECMA.Objects.Construction

private def eventName : Event → String
  | .define 8 k (.prim .undef) => if k == seedKey then "seed.init" else "step.init"
  | .define 8 k _ => if k == seedKey then "seed.write" else "step.write"
  | .privateAdd 8 id => if id == Classes.baseBrand then "base.init" else "delta.init"
  | .privateSet 8 id _ => if id == Classes.baseBrand then "base.write" else "delta.write"
  | .call 7 _ [] => "child.call"
  | .call 6 _ [] => "base.call"
  | _ => "unknown"

private def text (v : Option Int) := (v.map toString).getD "undefined"

private def inputs : List Int :=
  [-(2^160), -(2^130) - 1, 2^130 + 1, 2^160] ++
    (List.range 129).map (fun n => Int.ofNat n - 64)

private def execute (reading : Option File) (f : File) (x : Int) : IO (Observation × String) := do
  let some out := runFile reading f.name x (fun _ => {}) |
    throw (IO.userError "unsupported constructor")
  let some o := extract x out | throw (IO.userError "unrecognized result")
  return (o, String.intercalate "," (out.events.map eventName))

def run (stems : List String) : IO Unit := do
  if stems.isEmpty then throw (IO.userError "expected module paths")
  for stem in stems do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".mjs"))
    let source := readTS ts
    let emission := readJS js
    let some f := readPair ts js | throw (IO.userError ("unsupported pair " ++ stem))
    IO.println s!"{stem} verify {f.verify}"
    for x in inputs do
      let (o, log) ← execute source f x
      let actual ← execute emission f x
      unless actual == (o, log) && o == f.program.observe x do
        throw (IO.userError "unexpected constructor observation")
      let state := s!"{o.seed} {o.base} {text o.step} {text o.delta}"
      let result := (o.result.map toString).getD "TypeError"
      IO.println s!"{stem} {x} {result} {state} {f.holds o} {log}"

end ConstructorCases

def main := ConstructorCases.run
