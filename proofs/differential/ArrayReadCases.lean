import EcmaArrayRead

/- The runner supplies binary64 ranks including signed zero and NaNs,
   and paths to paired TypeScript and freshly compiled ESNext files. -/
namespace ArrayReadCases
open Primitive ECMA ECMA.Arrays

private def key (input : String) : IO JSNumber := do
  if input == "nan" then return .nan
  if input == "-z" then return .negZero
  let some bits := input.toInt? | throw (IO.userError "malformed key rank")
  let value := JSNumber.ord bits
  unless value.Valid do throw (IO.userError "invalid key rank")
  return value

private def encode : Value → String
  | .undef => "u"
  | .null => "null"
  | .big x => s!"i{x}"
  | .bool x => s!"b{x}"
  | .str s => "s" ++ String.intercalate "," (s.map fun c => toString c.toNat)
  | .num .nan => "nnan"
  | .num .negZero => "n-z"
  | .num (.ord r) => s!"n{r}"
  | .sym _ => "unsupported"

private def samples : List (List Int) :=
  [[], [0], [1], [-1], [0,1], [1,-1], [0,1,2], [2,0,1], [1,1,1],
    [2^256+1, -(2^256+1)], [0, 2^128, 1, -(2^128)],
    (List.range 17).map fun n => Int.ofNat n - 8]

private def mixed : Dense :=
  [.undef, .null, .big (2^128), .num .negZero, .num .nan, .bool true,
    .str [0xd800, 0x62], .num (.ord 0x7ff0000000000000), .bool false]

def runCases (stems : List String) : IO Unit := do
  let keys ← ((← (← IO.getStdin).readToEnd).trimAscii.toString.splitOn "\n").mapM key
  for i in keys, k in [:keys.length] do
    let a := encode (ECMA.Arrays.run mixed .length)
    let b := encode (ECMA.Arrays.run mixed (.index i))
    let c := encode (ECMA.Arrays.run mixed (.atIndex i))
    IO.println s!"mixed {k} {a} {b} {c}"
  for stem in stems, n in [:stems.length] do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".mjs"))
    let some f := readPair ts js | throw (IO.userError ("unsupported read in " ++ stem))
    for xs in samples, j in [:samples.length] do
      let positions := if f.index.isSome then keys else [.ord 0]
      for i in positions, k in [:positions.length] do
        let value := f.returned xs i
        let post := strict value (f.expected xs i)
        IO.println s!"{n} {j} {k} {encode value} {post}"

end ArrayReadCases

def main := ArrayReadCases.runCases
