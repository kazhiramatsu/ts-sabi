import ForInRead

namespace ECMA.Objects.ForIn.ReadTests
open Source
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

-- objects/forIn.ts and its emitted ESNext text.
private def source := letters "interface Bag {
    readonly [key: string]: bigint;
}

export function digits(obj: Bag): bigint {
    let acc = 0n;
    for (const key in obj) {
        acc = acc * 10n + obj[key];
    }
    return acc;
}
"
private def emitted := letters "export function digits(obj) {
    let acc = 0n;
    for (const key in obj) {
        acc = acc * 10n + obj[key];
    }
    return acc;
}
"

private theorem accepted : (readPair source emitted).isSome = true := by rfl'
private def digits := (readPair source emitted).get accepted
private theorem pair : Corresponds source emitted digits :=
  readPair_iff.mp (Option.some_get accepted).symm
example : digits.name = letters "digits" := by rfl'
example : ProgramCorrect source emitted := pair.correct

private def key (s : String) := Key.str (s.toList.map fun c => c.toNat.toUInt16)
private def cell (n : Int) (shown := true) : Descriptor := ⟨.data (.big n) false, shown, false⟩
private def hidden : Descriptor := ⟨.accessor (some 3) none, false, false⟩

private def sample (a b c d e f : Int) : Heap
  | 0 => { proto := some 1, props := [
      (key "b", cell c), (key "10", cell b), (key "a", hidden),
      (.sym 1, cell 900), (key "2", cell a)] }
  | 1 => { proto := some 2, props := [
      (key "c", cell e), (key "a", cell 902), (key "b", cell 903),
      (key "1", cell d), (key "d", cell 904 false)] }
  | 2 => { props := [(key "d", cell 905), (key "01", cell f), (.sym 2, cell 906)] }
  | _ => {}

private def expected := [key "2", key "10", key "b", key "1", key "c", key "01"]

-- Numeric property names are sorted within each object. A prototype's
-- index 1 follows the receiver's nonnumeric b. Hidden a and d suppress
-- inherited values, and neither the symbols nor a getter are visited.
private theorem sampleKeys (a b c d e f : Int) :
    enumerate (sample a b c d e f) 3 (some 0) [] = some expected := by cbv

private theorem sampleValues (file : File) (h : Hooks) (a b c d e f : Int) :
    file.invoke h 3 0 (sample a b c d e f) =
      some (outcome (sample a b c d e f) 0 expected
        ([a,b,c,d,e,f].foldl file.op.apply file.seed)) := by
  unfold File.invoke
  rw [sampleKeys]
  rfl'

example : enumerate (sample 1 2 3 4 5 6) 2 (some 0) [] = none := by cbv
example : enumerate (sample 1 2 3 4 5 6) 4 (some 0) [key "2", key "c"] =
    some [key "10", key "b", key "1", key "01"] := by cbv
example (h : Hooks) (a b c d e f : Int) :
    runFile (readJS emitted) (letters "digits") h 3 0 (sample a b c d e f) =
      some (outcome (sample a b c d e f) 0 expected
        (((((a * 10 + b) * 10 + c) * 10 + d) * 10 + e) * 10 + f)) := by
  have name : digits.name = letters "digits" := by rfl'
  have op : digits.op = .weighted 10 := by rfl'
  have seed : digits.seed = 0 := by rfl'
  simp [runFile, pair.2, name, sampleValues, op, seed, Operation.apply]
example (h : Hooks) :
    runFile (readTS source) (letters "digits") h 3 0 (sample 1 2 3 4 5 6) =
      some (outcome (sample 1 2 3 4 5 6) 0 expected 123456) := by
  have name : digits.name = letters "digits" := by rfl'
  simp only [runFile, pair.1, name, ↓reduceIte, sampleValues]
  rfl'
example (h : Hooks) : runFile (readTS source) (letters "other") h 3 0 (sample 1 2 3 4 5 6) =
    none := by rfl'

private def one (v : Int) : Heap := fun _ => { props := [(key "x", cell v)] }
example (v : Int) : Admitted (one v) 0 1 := by
  constructor
  · exact .next .root
  · intro k m d _ hit _
    cases hit with
    | own found =>
      simp only [one, Obj.own, List.lookup] at found
      split at found
      · cases found; exact ⟨v, false, rfl⟩
      · contradiction
    | parent _ parent _ => contradiction

-- A canonical index stops at 2^32 - 2. Negative zero, leading zeroes
-- and the next decimal name belong to the ordinary string group.
private def boundary : Obj :=
  { props := [(key "4294967295", cell 1), (key "-0", cell 2),
              (key "4294967294", cell 3), (key "00", cell 4), (key "0", cell 5)] }
example : listed boundary = [key "0", key "4294967294", key "4294967295",
    key "-0", key "00"] := by cbv

private def cycle : Heap := fun x => { proto := some x }
example : enumerate cycle 8 (some 0) [] = none := by rfl'

private def js (stmt : String) (binding := "const key in obj") (seed := "0n") :=
  letters ("export function digits(obj) { let acc = " ++ seed ++ "; for (" ++ binding ++
    ") {" ++ stmt ++ "} return acc; }")
private def body := "acc = acc * 10n + obj[key];"
private def run (stmt : String) (seed := "0n") : Option Int := do
  let f ← readJS (js stmt "const key in obj" seed)
  let some out := f.invoke (fun _ _ _ => unsupported) 3 0 (sample 1 2 3 4 5 6) | none
  let .ok (.prim (.big n)) := out.result | none
  return n

example : run "acc += obj[key];" = some 21 := by
  simp only [run, sampleValues]
  rfl'
example : run "acc -= obj[key];" "-1n" = some (-22) := by
  simp only [run, sampleValues]
  rfl'
example : run "acc *= obj[key];" "1n" = some 720 := by
  simp only [run, sampleValues]
  rfl'
example : run "acc = acc * -2n + obj[key];" = some (-12) := by
  simp only [run, sampleValues]
  rfl'

example : readTS emitted = none := by rfl'
example : readJS source = none := by rfl'
example : readPair source (js "acc += obj[key];") = none := by rfl'
example : readPair source (js body "const key in obj" "1n") = none := by rfl'
example : readJS (js body "const key of obj") = none := by rfl'
example : readJS (js body "const key in other") = none := by rfl'
example : readJS (js body "const acc in obj") = none := by rfl'
example : readJS (js body "const obj in obj") = none := by rfl'
example : readJS (js body "const key in obj" "00n") = none := by rfl'
example : readJS (js body "const key in obj" "0") = none := by rfl'
example : readJS (js "acc += obj[other];") = none := by rfl'
example : readJS (js "acc += other[key];") = none := by rfl'
example : readJS (js "acc + = obj[key];") = none := by rfl'
example : readJS (js "obj[key] = acc;") = none := by rfl'
example : readJS (js "delete obj[key]; acc += obj[key];") = none := by rfl'
example : readJS (js "acc += obj[key]; break;") = none := by rfl'
example : readJS (letters "export function digits(obj) { let acc = 0n;
  for (const key in obj) { acc += obj[key]; }
  return\r\nacc; }") = none := by rfl'

end ECMA.Objects.ForIn.ReadTests
