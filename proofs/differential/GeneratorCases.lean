import GeneratorRead

/- generators.mjs checks the source against a fixed literal before compiling.
   Here the two actual input texts must decode independently to the same
   generator, including every yield in its cleanup block. -/
namespace GeneratorCases
open ECMA.Generators ECMA.Objects

private def value : Val → String
  | .prim (.big x) => toString x ++ "n"
  | .prim .undef => "undefined"
  | .prim .null => "null"
  | .prim (.bool b) => toString b
  | .prim (.str []) => "empty"
  | .prim (.sym 0) => "sym"
  | .ref id => "ref" ++ toString id
  | _ => "unexpected"

private def render : Reply → String
  | .ok result => (if result.done then "d:" else "y:") ++ value result.value
  | .error (.thrown v) => "t:" ++ value v
  | .error _ => "error"

private def method : Request → String
  | .next _ => "n"
  | .return _ => "r"
  | .throw _ => "t"

-- Continue after abrupt replies and completion. Five calls include
-- every suspension point and at least one call on the completed object.
private def requests : List Val → List (List Request)
  | [] => [[]]
  | v :: vs =>
    let tails := requests vs
    [Request.next v, .return v, .throw v].flatMap fun q => tails.map (q :: ·)

def run (args : List String) : IO Unit := do
  let [src, js] := args | throw (IO.userError "expected source and emission paths")
  let input := Source.letters (← IO.FS.readFile src)
  let output := Source.letters (← IO.FS.readFile js)
  let some file := readPair input output | throw (IO.userError "generator pair rejected")
  unless file.name == Source.letters "stream" do throw (IO.userError "expected stream")
  let heap : Heap := fun _ => {}
  let inputs : List Int := [-7, 0, 2^100 + 3]
  let sent : List Val := [.big 0, .big (-3), .undef, .bool false, .ref 0, .prim .null,
    .prim (.str []), .prim (.sym 0)]
  for x in inputs do
    for v in sent do
      for qs in requests [.big 91, v, .ref 1, .big (-73), .undef] do
        let some out := drive (file.start x) heap qs | throw (IO.userError "unsupported request")
        let .completed := out.state | throw (IO.userError "generator did not complete")
        unless out.events.isEmpty do throw (IO.userError "unexpected heap observation")
        IO.println (value (.big x) ++ " " ++ value v ++ " " ++ String.join (qs.map method) ++
          " " ++ String.intercalate "," (out.replies.map render))

end GeneratorCases

def main := GeneratorCases.run
