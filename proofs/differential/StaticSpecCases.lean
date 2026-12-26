import ObjectStaticRead

/- Run each class definition once. The next bigint argument depends
   on the last public reply. Observe the private state and the order
   of calls through the verifier, never through the public client. -/
namespace StaticSpecCases
open ECMA.Objects ECMA.Objects.Statics
open ECMA.Objects.Classes (parent derived baseBrand childBrand)

private def input (n : Nat) (last : Int) : Int :=
  match n % 8 with
  | 0 => 1
  | 1 => 0
  | 2 => 2 ^ 145 + n
  | 3 => -last
  | 4 => -(2 ^ 130) - n
  | 5 => last - n
  | 6 => -1
  | _ => 2 * last + 3

private def calls (xs : List Event) : String :=
  String.intercalate "," (xs.filterMap fun
    | .call 6 _ _ => some "get"
    | .call 7 _ _ => some "has"
    | .call 8 _ _ => some "step"
    | .call .. => some "unknown"
    | _ => none)

private def borrowed (p : Program) (s : Heap) (receiver : Val) : IO String := do
  let some out := call p.methods 8 receiver [.big 100] s |
    throw (IO.userError "unsupported borrowed method")
  let result ← match out.result with
    | .ok (.prim (.big i)) => pure (toString i)
    | .error (.error .typeError) => pure "TypeError"
    | _ => throw (IO.userError "unexpected borrowed result")
  unless out.events.length == 2 do throw (IO.userError "unexpected write")
  return result ++ " " ++ calls out.events

private def number (s : Heap) (ref : Ref) (name : PrivateName) : IO Int := do
  let some (.field (.prim (.big n))) := privateFind s ref name |
    throw (IO.userError "missing static private slot")
  return n

def run (stems : List String) : IO Unit := do
  if stems.isEmpty then throw (IO.userError "expected module paths")
  for stem in stems do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".mjs"))
    let some f := readPair ts js | throw (IO.userError ("unsupported pair " ++ stem))
    IO.println s!"{stem} verify {f.verify}"
    let p := f.program
    let some start := p.initialize (fun _ => {}) | throw (IO.userError "static initialization failed")
    let initial ← number start.heap derived.ctor childBrand
    let base ← number start.heap parent.ctor baseBrand
    IO.println s!"{stem} init {initial} {base} {calls start.events}"
    let mut s := start.heap
    let mut last : Int := 0
    for n in [:128] do
      let delta := input n last
      let some out := p.invoke delta s | throw (IO.userError "unsupported tick")
      let some o := extract start.heap s delta out | throw (IO.userError "unexpected response")
      unless o == p.observe o.before delta do throw (IO.userError "prediction mismatch")
      let values := s!"{o.before} {o.input} {o.after} {o.result} {o.base}"
      IO.println s!"{stem} {n} {values} {o.baseBrand} {o.ownBrand} {f.holds o} {calls out.events}"
      last := o.result
      s := out.heap
    for receiver in [baseRef, .ref derived.prototype, .undef] do
      IO.println s!"{stem} borrowed {← borrowed p s receiver}"

end StaticSpecCases

def main := StaticSpecCases.run
