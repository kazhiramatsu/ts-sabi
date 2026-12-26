import EcmaArraySortRead

namespace ArraySortCases
open ECMA.Arrays.Sort

private def words : Nat → List (List Int)
  | 0 => [[]]
  | n + 1 => [-1, 0, 1].flatMap fun v => (words n).map fun xs => v :: xs

private def samples : List (List Int) :=
  (List.range 5).flatMap words ++
    [[2^170+1, -(2^170+1)], [0, 2^90, 3, -(2^90)], [2,-2,1,-1,2,0],
      (List.range 17).map fun n => Int.ofNat (n*11 % 9) - 4]

private def listText [ToString α] (xs : List α) :=
  "[" ++ String.intercalate "," (xs.map toString) ++ "]"

private def checkPost (f : File) (xs : List Int) (c : Int) (ys : List Int) : IO Bool := do
  let some b := f.checked xs c ys | throw (IO.userError "unexpected spec failure")
  let .ok t := (f.post xs c ys).execute | throw (IO.userError "unexpected typed failure")
  if b != t then throw (IO.userError "inconsistent postcondition")
  return b

def run (stems : List String) : IO Unit := do
  for stem in stems, n in [:stems.length] do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".mjs"))
    let some f := readPair ts js | throw (IO.userError ("invalid sort in " ++ stem))
    let captures : List Int := if f.capture.isSome then [-3, 0, 1, 2, 2^80] else [0]
    for xs in samples, j in [:samples.length] do
      for c in captures do
        let some y := f.output xs c | throw (IO.userError "unexpected callback failure")
        let some copied := f.method.runtime f.comparison c (ECMA.Arrays.Sparse.copy xs)
          | throw (IO.userError "copy failed")
        let some mutated := Method.inPlace.runtime f.comparison c (ECMA.Arrays.Sparse.copy xs)
          | throw (IO.userError "in-place sort failed")
        let values := ECMA.Arrays.Sparse.Dense.values
        if copied.aliases || !mutated.aliases || values copied.original != some xs ||
            values mutated.original != some y || values mutated.result != some y then
          throw (IO.userError "incorrect array identity or mutation")
        let .ok typed := (f.typed xs c).execute | throw (IO.userError "typed callback failed")
        if typed != y then throw (IO.userError "typed output differs")
        let changed := y.mapIdx fun i x => if i + 1 = y.length then x + 1 else x
        let answers ← [y, y.dropLast, y ++ [0], changed, y.reverse].mapM (checkPost f xs c)
        let posts := String.intercalate " " (answers.map toString)
        IO.println s!"{n} {j} {c} {listText y} {posts}"

end ArraySortCases

def main := ArraySortCases.run
