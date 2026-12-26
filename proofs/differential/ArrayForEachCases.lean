import EcmaArrayForEachRead

namespace ArrayForEachCases
open Primitive ECMA.Arrays.Sparse.ForEach
open ECMA.Arrays.Sparse (Key box element State)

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

def runCases (stems : List String) : IO Unit := do
  let keys ← ((← (← IO.getStdin).readToEnd).trimAscii.toString.splitOn "\n").mapM key
  for stem in stems, n in [:stems.length] do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".mjs"))
    let some f := readPair ts js | throw (IO.userError ("invalid guarded forEach in " ++ stem))
    for xs in samples, j in [:samples.length] do
      for v in ([-2, 0, 2^256+1] : List Int) do
        let actual := f.execute xs v
        if actual.error.isSome then throw (IO.userError "unexpected forEach exception")
        for x in keys, k in [:keys.length] do
          let some o := f.output xs v x | throw (IO.userError "unexpected guarded forEach error")
          if actual.state.inspect (.numeric x) ≠ some o then throw (IO.userError "compaction disagrees")
          if o ≠ f.typed xs v x then throw (IO.userError "array observation disagrees")
          let ok := f.judge xs v x
          if ok != f.symbolic xs.length (.numeric x) (element xs (.numeric x)) v then
            throw (IO.userError "symbolic answer disagrees")
          IO.println s!"{n} {j} {v} {k} {o.length} {o.has} {encode (box o.get)} {ok}"

end ArrayForEachCases

def main := ArrayForEachCases.runCases
