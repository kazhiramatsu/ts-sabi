import GeneratorDelegateRead

namespace DelegateSourceCases
open ECMA.Objects ECMA.GeneratorDelegate
open ECMA.Generators (Request)

private def modes : List String :=
  ["relay","absent","close","closeError","pauseReturn","pauseThrow","done"]

private def target (mode : String) (v : Val) : Heap :=
  let h := Relay.heap v
  let methods := if mode == "absent" then [(nextKey,Relay.data (.ref 21))]
    else [(nextKey,Relay.data (.ref 21)),(returnKey,Relay.data (.ref 22))]
  if ["absent","close","closeError"].contains mode then put h 2 {props := methods} else h

private def profile (mode : String) : Host :=
  {Relay.host with hooks := fun fn receiver args =>
    if fn == 22 && args.isEmpty then
      if mode == "closeError" then abrupt (.thrown (.big (-911))) else ret (.ref 4)
    else if (fn == 22 && mode == "pauseReturn") || (fn == 23 && mode == "pauseThrow") then ret (.ref 3)
    else if fn == 21 && mode == "done" then ret (.ref 4)
    else Relay.hooks fn receiver args}

private def value : Val → String
  | .prim .undef => "_"
  | .prim (.big n) => toString n
  | .prim (.sym 3) => "symbol"
  | .ref 90 => "object"
  | _ => "unexpected"

private def reply : Reply → String
  | .ok (.shared 3) => "shared"
  | .ok (.ordinary r) => (if r.done then "=" else "+") ++ value r.value
  | .error (.thrown v) => "!" ++ value v
  | .error (.error .typeError) => "TypeError"
  | _ => "unexpected"

private def event : Event → String
  | .call f (.ref self) args =>
    toString self ++ "." ++ toString f ++ "(" ++ String.intercalate "," (args.map value) ++ ")"
  | _ => "unexpected"

private def sequences : Nat → List String
  | 0 => [""]
  | n+1 => (sequences n).flatMap fun calls => ["N","R","T"].map (calls ++ ·)

private def request (kind : Char) (v : Val) : Request :=
  match kind with
  | 'N' => .next v
  | 'R' => .return v
  | _ => .throw v

private def args : List Val := [.big 99,.ref 90,.undef,.big (-9),.prim (.sym 3)]
private def results : List Val := [.big 0,.big (-1267650600228229401496703205377),.ref 90]

def runCases (files : List String) : IO Unit := do
  let all := sequences 5
  let opened := (sequences 4).map ("N" ++ ·)
  for (file, id) in files.zipIdx do
    let source := Source.letters (← IO.FS.readFile (file ++ ".ts"))
    let targetText := Source.letters (← IO.FS.readFile (file ++ ".mjs"))
    let some decoded := readPair source targetText
      | throw (IO.userError ("Unsupported source or changed output for " ++ file))
    for mode in modes do
      for v in results do
        for label in (if mode == "relay" then all else opened) do
          let qs := List.zipWith request label.toList args
          let some batch := runFile (some decoded) (Source.letters "relay")
              (profile mode) 1 (target mode v) qs
            | throw (IO.userError ("Unsupported suspension in " ++ file ++ " " ++ label))
          IO.println (String.intercalate " " [toString id, mode, value v, label,
            String.intercalate "," (batch.replies.map reply),
            if batch.events.isEmpty then "-" else String.intercalate "," (batch.events.map event)])

end DelegateSourceCases

def main (args : List String) : IO Unit := DelegateSourceCases.runCases args
