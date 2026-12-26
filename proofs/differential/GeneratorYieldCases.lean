import GeneratorYieldRead

namespace GeneratorYieldCases
open ECMA.Objects ECMA.Generators.Yields
open ECMA.Generators (Reply Request)

private def value : Val → String
  | .prim .undef => "_"
  | .prim (.big n) => toString n
  | .prim (.sym 3) => "symbol"
  | .ref 90 => "object"
  | _ => "unexpected"

private def describe (f : File) (x : Int) : Reply → String
  | .ok ⟨v,true⟩ => "=" ++ value v
  | .ok ⟨.prim (.big n),false⟩ => "+" ++ toString n ++ ":" ++ toString (f.post.eval (f.args x n))
  | .error (.thrown v) => "!" ++ value v
  | _ => "unexpected"

private def sequences : Nat → List String
  | 0 => [""]
  | n+1 => (sequences n).flatMap fun calls => ["N","R","T"].map (calls ++ ·)

private def request (kind : Char) (v : Val) : Request :=
  match kind with
  | 'N' => .next v
  | 'R' => .return v
  | _ => .throw v

private def args : List Val := [.big 99,.ref 90,.prim (.sym 3),.undef,.big (-9)]
private def inputs : List Int :=
  [-340282366920938463463374607431768211457,-2,0,1,340282366920938463463374607431768211457]

def runCases (files : List String) : IO Unit := do
  let histories := sequences 5
  for (file,i) in files.zipIdx do
    let ts := Source.letters (← IO.FS.readFile (file ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (file ++ ".js"))
    let some f := readPair ts js | throw (IO.userError ("unsupported pair " ++ file))
    for x in inputs do
      let run := fun (qs : List Request) => runFile (some f) f.name x (fun _ => {}) qs
      let some full := run (canonical (f.output x)) | throw (IO.userError "failed canonical execution")
      let .completed := full.state | throw (IO.userError "unfinished canonical run")
      let row := s!"{i} {x} "
      IO.println (row ++ "canonical " ++ toString (f.judge x) ++ " " ++
        String.intercalate "," (full.replies.map (describe f x)))
      for label in histories do
        let some batch := run (List.zipWith request label.toList args)
          | throw (IO.userError ("execution failed " ++ label))
        unless batch.events.isEmpty do throw (IO.userError "unexpected heap event")
        IO.println (row ++ label ++ " " ++ String.intercalate "," (batch.replies.map (describe f x)))

end GeneratorYieldCases

def main (args : List String) : IO Unit := GeneratorYieldCases.runCases args
