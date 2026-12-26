import ObjectComputedRead

/- Compare both readers, the actual assign/spread heap and the
   contract checker against the compiled module. -/
namespace ComputedCases
open ECMA.Objects ECMA.Objects.Computed

private def inputs : List Int :=
  [-(2^160), -(2^130) - 1, 2^130 + 1, 2^160] ++
    (List.range 129).map (fun n => Int.ofNat n - 64)

private def name (k : Key) : String :=
  if k == leftKey then "left" else if k == rightKey then "right"
  else if k == valueKey then "value" else if k == indexKey then "2" else "unknown"

private def keys (ks : List Key) := String.intercalate "," (ks.map name)
private def text (x : Option Int) := (x.map toString).getD "undefined"

private def execute (reading : Option File) (f : File) (x : Int) : IO Snapshot := do
  let some out := runFile reading f.name x (fun _ => {}) |
    throw (IO.userError "unsupported copy")
  let some actual := extract x out | throw (IO.userError "unexpected descriptors")
  return actual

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
      let state ← execute source f x
      let other ← execute emission f x
      unless state == other && state == f.program.snapshot x do
        throw (IO.userError "unexpected copy state")
      let o := state.observed
      let values := s!"{o.result} {o.total} {text o.left} {o.right} {o.calls}"
      let before := s!"{keys state.sourceKeys} {state.sourceLeft} {state.leftVisible} {state.valueVisible}"
      let after := s!"{keys state.copiedKeys} {state.copiedIndex} {text state.copiedValue}"
      IO.println s!"{stem} {x} {values} {before} {after} {f.holds o}"

end ComputedCases

def main := ComputedCases.run
