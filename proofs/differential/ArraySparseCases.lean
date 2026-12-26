import EcmaArraySparseRead

namespace ArraySparseCases
open Primitive ECMA.Arrays.Sparse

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

private def operations : List (State → JSNumber → Completion) := [
  fun a x => a.write (.numeric x) .undef,
  fun a x => (a.write (.numeric x) (.big 17)).bind fun s => s.erase (.numeric x),
  fun a x => a.assignLength x,
  fun a x => (a.pin (.nat 2)).assignLength x,
  fun a x => ((a.pin (.nat 1)).pin (.nat 3)).defineLength x true,
  fun a x => { a with writable := false : State }.write (.numeric x) (.big (-1)),
  fun a x => { a with writable := false : State }.assignLength x,
  fun a x => { a with writable := false : State }.defineLength x false,
  fun a x => { a with extensible := false : State }.write (.numeric x) (.big 18),
  fun a x => { a with extensible := false : State }.assignLength x,
  fun a x => (a.pin (.nat 2)).erase (.numeric x),
  fun a x => (a.write (.numeric x) (.big 7)).bind fun s =>
    (s.assignLength (.fromBig 1)).bind fun t => t.assignLength (.fromBig 6)
]

private def summary (out : Completion) (i : JSNumber) : String :=
  let a := out.state
  let error := match out.error with
    | none => "ok"
    | some .typeError => "TypeError"
    | some .rangeError => "RangeError"
    | some .referenceError => "ReferenceError"
  let probes := [0, 1, 2, 3, 4, 7, 4294967294, 4294967295].map Key.nat ++ [.numeric i]
  let cells := String.intercalate " " (probes.map fun k => if a.has k then encode (a.get k) else "-")
  s!"{error} {a.length} {a.writable} {cells} {encode (a.atIndex i)} {encode (a.atIndex (.fromBig (-1)))}"

def runCases (stems : List String) : IO Unit := do
  let keys ← ((← (← IO.getStdin).readToEnd).trimAscii.toString.splitOn "\n").mapM key
  let input := copy [1, 2, 3, 4, 5]
  for op in operations, n in [:operations.length] do
    for x in keys, j in [:keys.length] do
      IO.println s!"raw {n} {j} {summary (op input x) x}"
  for stem in stems, n in [:stems.length] do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".mjs"))
    let some f := readPair ts js | throw (IO.userError ("invalid sparse update in " ++ stem))
    for xs in samples, j in [:samples.length] do
      for v in ([-2, 0, 2^256+1] : List Int) do
        for x in keys, k in [:keys.length] do
          let some o := f.output xs v x | throw (IO.userError "unexpected sparse update error")
          if o ≠ f.typed xs v x then throw (IO.userError "array observation disagrees")
          let ok := f.judge xs v x
          if ok != f.symbolic xs.length (.numeric x) (element xs (.numeric x)) v then
            throw (IO.userError "symbolic answer disagrees")
          IO.println s!"{n} {j} {v} {k} {o.length} {o.has} {encode (box o.get)} {ok}"

end ArraySparseCases

def main := ArraySparseCases.runCases
