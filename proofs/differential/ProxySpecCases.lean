import ObjectProxySpecRead

/- For each of the 64 descriptor combinations, exercise the eight
   arithmetic cases at zero, negative and large bigint values. -/
namespace ProxySpecCases
open ECMA.Objects ECMA.Objects.Proxy.SourceProgram
open ECMA.Objects.Proxy.SourceProgram.Spec

private def field (bits : Nat) (v : Int) : Field :=
  ⟨v, bits.testBit 0, bits.testBit 1, bits.testBit 2⟩

private def input (op : Change) (n : Nat) : Cell × Int :=
  let v : Int := if n.testBit 6 then 0 else if n.testBit 1 then -(2^130) else 17
  let x := if n.testBit 7 then v else v + 1
  let desired := if n.testBit 8 then x else x + 1
  let y := if op = .add then desired - v else desired + v
  (⟨field n x, field (n/8) y⟩, v)

private def bits (d : Field) := d.writable.toNat + 2 * d.enumerable.toNat + 4 * d.configurable.toNat

def run (stems : List String) : IO Unit := do
  if stems.isEmpty then throw (IO.userError "expected module paths")
  for stem in stems do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".mjs"))
    let some f := Spec.readPair ts js | throw (IO.userError ("unsupported proxy pair " ++ stem))
    IO.println s!"{stem} verify {f.verify}"
    for n in [:512] do
      let (c, v) := input f.change n
      let some out := f.program.invoke places v (heap c) | throw (IO.userError "unsupported heap")
      let some o := extract places c v out | throw (IO.userError "unknown completion")
      unless o == f.observe c v do throw (IO.userError "unexpected observation")
      let some final := layout (out.heap 0) | throw (IO.userError "unexpected descriptor change")
      let flags := bits final.x + 8 * bits final.y
      let result := (o.result.map toString).getD "TypeError"
      IO.println s!"{stem} {n} {o.afterX} {o.afterY} {result} {flags} {o.calls} {f.holds o}"

end ProxySpecCases

def main := ProxySpecCases.run
