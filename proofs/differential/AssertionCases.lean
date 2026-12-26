import AssertionsRead

namespace AssertionCases
open ECMA.Assertions

private def ascii (s : List UInt16) := String.ofList (s.map (fun c => Char.ofNat c.toNat))
private def name (s : List Nat) := String.ofList (s.map Char.ofNat)

-- The first thirteen inputs are in verdict order. Extra values probe
-- payloads sharing the same type and truthiness, including thrown NaN.
private def inputs : List Input := samples.map Sample.value ++ [
  .prim (.num .nan), .prim (.num .negZero),
  .prim (.num (.ord 9218868437227405312)), .prim (.num (.ord (-9218868437227405312))),
  .prim (.num (.ord 1)), .prim (.big (2^180)), .prim (.big (-(2^180))),
  .prim (.str [0xd800]), .prim (.str [0xd83d, 0xde00]), .prim (.sym 123),
  .obj 1, .obj 2, .fn 3, .obj 4, .fn 5]

private def kind : ErrorKind → String
  | .error => "Error"
  | .typeError => "TypeError"
  | .rangeError => "RangeError"
  | .referenceError => "ReferenceError"

private def showResult (script : Script) (role : Role) (v : Input) : IO String := do
  match script.execute role v with
  | .returned (.bool b) => return s!"bool={b}"
  | .returned .undef => return "undefined"
  | .error k msg => return s!"{kind k}={ascii msg}"
  | .thrown arg =>
    match script.outcome v, arg with
    | .threw .argument, _ => return "argument"
    | .threw (.text _), .prim (.str s) => return s!"text={ascii s}"
    | _, _ => throw (IO.userError "unexpected thrown value")
  | _ => throw (IO.userError "unexpected return value")

private def verdict : Option Observation → String
  | none => "ok"
  | some o => s!"{o.inGuard} {o.sample.label} {o.actual} {o.expected}"

def run (stems : List String) : IO Unit := do
  if stems.isEmpty then throw (IO.userError "expected assertion modules")
  for stem in stems do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".mjs"))
    let some f := readPair ts js | throw (IO.userError ("unsupported assertion " ++ stem))
    let some emitted := readJS js | throw (IO.userError "unreadable JavaScript")
    IO.println s!"{stem} {f.count} {f.verify}"
    for role in f.roles do
      let id := name (f.nameOf role)
      IO.println s!"{stem} {id} {verdict (f.verdict role)}"
      for (v, i) in inputs.zipIdx do
        let source ← showResult f.script role v
        let js ← showResult emitted role v
        unless source == js do throw (IO.userError "different completion")
        let inside := (f.domainOf role).holds v
        IO.println s!"{stem} {id} {i} {inside} {f.expected role v} {js}"

end AssertionCases

def main := AssertionCases.run
