import RegExpExact
import RegExpIndexExact

/- Observe the Unicode non-word-boundary assertion without changing the
   normative search in response to engine-specific zero-width matches. -/
namespace RegExpBoundaryCases
open ECMA.RegExp JSText

private def samples : List Units :=
  [[48,0xd800,0xdc00,48], [97,0xd83d,0xde00,98], [48,0xd83d,0xde00,48],
   [97,0xd83d,0xde00], [], [97], [97,98], [0xd83d,0xde00], [97,0xd800,98],
   [97,0xdc00,98], [97,32,98], [97,10,98]]

private def source (stem : String) : IO (List Nat × List Nat) := do
  return (Source.letters (← IO.FS.readFile (stem ++ ".ts")),
    Source.letters (← IO.FS.readFile (stem ++ ".js")))

private def inspect (label stem : String) (start : JSNumber) : IO Unit := do
  let (ts,js) ← source stem
  let some file := Index.readPair ts js | throw (IO.userError ("decode failed " ++ stem))
  for (xs,i) in samples.zipIdx do
    let result := file.execute xs start
    let .ok found := result.result | throw (IO.userError "unexpected exception")
    let some index := result.cell.lastIndex.toBig? | throw (IO.userError "invalid index")
    IO.println s!"{label}-{i} {found} {index} {file.post xs result.cell.lastIndex}"

def run : List String → IO Unit
  | [plain,sticky,multiline,lookahead] => do
      let (ts,js) ← source plain
      let some file := readPair ts js | throw (IO.userError ("decode failed " ++ plain))
      let some word := file.findExact | throw (IO.userError "expected counterexample")
      unless word == samples.headD [] do throw (IO.userError "unexpected witness")
      for (xs,i) in samples.zipIdx do
        IO.println s!"check-{i} {file.returned xs} {file.wanted xs} {file.judge xs}"
      inspect "sticky" sticky (.fromBig 2)
      inspect "multi" multiline (.fromBig 2)
      inspect "ahead" lookahead (.ord 0)
  | _ => throw (IO.userError "expected four modules")

end RegExpBoundaryCases

def main := RegExpBoundaryCases.run
