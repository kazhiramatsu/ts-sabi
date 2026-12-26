import ObjectFactoryRead

/- Compare actual retained receivers, including equal inputs, plus two
   out-of-contract probes that separate instanceof and private brands. -/
namespace FactoryCases
open ECMA.Objects ECMA.Objects.Factory

private def samples : List Int :=
  [0, 0, 1, 1, -1, 2^160, -(2^160)] ++ (List.range 17).map (fun n => Int.ofNat n - 8)

-- The same final heap is probed quadratically many times. Use a
-- finite lookup table for its allocated prefix while retaining the
-- original heap for all other locations.
private def cache (s : Heap) (slots : Array Obj) : Heap :=
  fun j => if h : j < slots.size then slots[j] else s j

private def snapshot (s : Heap) (n : Nat) := Array.ofFn (fun i : Fin n => s i.val)

private theorem cache_eq (s : Heap) (n : Nat) : cache s (snapshot s n) = s := by
  funext j
  unfold snapshot cache
  split <;> simp

private def execute (reading : Option File) (f : File) : IO Heap := do
  let some out := runFile reading f.name samples (fun _ => {}) |
    throw (IO.userError "unexpected unsupported run")
  let .ok refs := out.result | throw (IO.userError "unexpected exception")
  unless refs == outputs 0 samples do throw (IO.userError "unexpected factory result")
  return cache out.heap (snapshot out.heap (obj samples.length))

private def identity (s : Heap) (i j : Nat) : Option String := do
  let a ← (s (obj i)).proto
  let b ← (s (obj j)).proto
  let .data (.ref ca) _ := (← (s a).own constructorKey).kind | none
  let .data (.ref cb) _ := (← (s b).own constructorKey).kind | none
  let .data (.ref ma) _ := (← (s a).own sameKey).kind | none
  let .data (.ref mb) _ := (← (s b).own sameKey).kind | none
  let .data (.ref oa) _ := (← (s a).own ownsKey).kind | none
  let .data (.ref ob) _ := (← (s b).own ownsKey).kind | none
  let .accessor (some ga) none := (← (s a).own Classes.key).kind | none
  let .accessor (some gb) none := (← (s b).own Classes.key).kind | none
  return s!"{obj i == obj j} {a == b} {ca == cb} {ma == mb} {oa == ob} {ga == gb}"

private def unusual (s : Heap) (k j : Nat) : Option String := do
  let other := Val.ref (obj j)
  let .ok a := (← Test.same.evaluate k other s).result | none
  let .ok b := (← Test.owns.evaluate k other s).result | none
  let v ← match (← call hooks (getter k) other [] s).result with
    | .ok (.prim (.big value)) => some (toString value)
    | .error (.error .typeError) => some "TypeError"
    | _ => none
  return s!"{a} {b} {v}"

private def line (s : Heap) (f : File) (x : Int) (i : Nat) (old : Option Nat) :
    Option String := do
  let o ← extract s x i old
  _root_.guard (o == f.program.observe x old.isSome)
  let who := (old.map toString).getD "none"
  let same ← identity s i (old.getD i)
  let pair := s!"{o.same} {o.owns} {o.reverseSame} {o.reverseOwns}"
  return s!"{i} {who} {x} {o.value} {pair} {same} {f.holds o}"

private def extra (s : Heap) (p : Program) (i : Nat) : Option String := do
  let k := p.owner i
  let j := samples.length
  let forged ← unusual (newInstance s (obj j) (refs k)) k j
  let out ← ordinarySetPrototypeOf 0 (obj i) none s
  let .ok .true := out.result | none
  let detached ← unusual out.heap k i
  return s!"{i} {forged} {detached}"

private def emit (stem : String) (a b : Option String) : IO Unit := do
  let some text := a | throw (IO.userError "unexpected source result")
  unless b == a do throw (IO.userError "unexpected emission result")
  IO.println (stem ++ " " ++ text)

def run (stems : List String) : IO Unit := do
  if stems.isEmpty then throw (IO.userError "expected module paths")
  for stem in stems do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".mjs"))
    let some f := readPair ts js | throw (IO.userError ("unsupported pair " ++ stem))
    let src ← execute (readTS ts) f
    let dst ← execute (readJS js) f
    IO.println s!"{stem} verify {f.verify}"
    for (x, i) in samples.zipIdx do
      for old in none :: (List.range i).map some do
        emit stem (line src f x i old) (line dst f x i old)
      emit stem (extra src f.program i) (extra dst f.program i)

end FactoryCases

def main := FactoryCases.run
