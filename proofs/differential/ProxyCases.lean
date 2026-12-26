import ObjectProxyRead

/- Read the exact compiler input and output independently. For each
   matched pair observe the completion, both field values and every
   descriptor flag following the proxy call, including thrown calls. -/
namespace ProxyCases
open ECMA.Objects ECMA.Objects.Proxy.SourceProgram

private def field (flags : Nat) (value : Int) : Field :=
  ⟨value,flags.testBit 0,flags.testBit 1,flags.testBit 2⟩

private def bits (f : Field) : Nat :=
  f.writable.toNat + f.enumerable.toNat * 2 + f.configurable.toNat * 4

private def check (name src emitted : String) : IO Unit := do
  let ts := Source.letters (← IO.FS.readFile src)
  let js := Source.letters (← IO.FS.readFile emitted)
  let some file := readPair ts js | throw (IO.userError "bad pair")
  unless file.name == Source.letters name do throw (IO.userError "unexpected function")
  let a : Places := ⟨0,1,by decide⟩
  let input : List Int := [0,1,-3,7,2^100 + 31]
  for n in List.range 64 do
    for x in input do
      for y in input do
        for v in input do
          let obj : Obj := {props := [(xKey,(field n x).descriptor),
            (yKey,(field (n/8) y).descriptor)]}
          let heap : Heap := fun i => if i = 0 then obj else {}
          let some out := file.invoke a v heap | throw (IO.userError "unsupported")
          let some cell := layout (out.heap 0) | throw (IO.userError "bad output")
          let answer := match out.result with
            | .ok (.prim (.big z)) => toString z
            | .error (.error .typeError) => "TypeError"
            | _ => "bad"
          IO.println (String.intercalate " " [answer,toString cell.x.value,toString cell.y.value,
            toString (bits cell.x + 8 * bits cell.y)])

def run (args : List String) : IO Unit := do
  let [src,emitted,other,out] := args | throw (IO.userError "expected two source and emission pairs")
  check "adjust" src emitted
  check "scale" other out

end ProxyCases

def main := ProxyCases.run
