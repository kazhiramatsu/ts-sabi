import EcmaArrayForEachFile
import EcmaArraySparseSyntax

/- Reuse the sparse array declaration, edit and contract grammar. The
   only callback statements are independent if blocks testing the index
   against distinct, increasing uint32 literals. Arrow parameters cannot
   shadow captures. The callback edits the same fresh spread copy. -/
namespace ECMA.Arrays.Sparse.ForEach
open Source

namespace Reader
open Sparse.Reader

-- Parse a sequence of edits between the actual module's declaration
-- and return statements. Each callback block must be nonempty.
private structure Context where
  typed : Bool
  fuel : Nat
  params : Parameters
  init : List Item
  output : Ident
  ret : List Item
  position : Ident

private def commands (ctx : Context) (raw : List Item) : Option (List Edit) := do
  let full := ctx.init ++ [.punct 59] ++ raw ++ ctx.ret
  let (out, edits) ← Sparse.Reader.body ctx.typed ctx.fuel ctx.params full
  _root_.guard (out == ctx.output)
  return edits

private def events (ctx : Context) : List Item → Option (List Event)
  | [] => some []
  | .word keyword :: .group 40 cond :: .group 123 block :: rest => do
    _root_.guard (keyword == letters "if")
    let (.binary .eq (.var i) (.natural _ n), []) ← Scalar.parse ctx.fuel 1 cond | none
    _root_.guard (i == ctx.position)
    if h : n < NativeArray.limit then
      let edits ← commands ctx block
      return ⟨⟨n,h⟩, edits⟩ :: (← events ctx rest)
    else none
  | _ => none

private def body (typed : Bool) (fuel : Nat) (p : Parameters) (raw : List Item) :
    Option (Ident × List Edit × Ident × Ident × List Event) := do
  let init :: rest := raw.splitOnP (Item.atCode 59) | none
  let .word _ :: .word out :: _ := init | none
  let statements := if rest.getLast?.any List.isEmpty then rest.dropLast else rest
  let ret :: [.word receiver, .punct 46, .word call, .group 40 callback] :: earlier :=
    statements.reverse | none
  let [.group 40 [.word item, .punct 44, .word index], .arrow, .group 123 block] := callback | none
  _root_.guard (receiver == out && call == letters "forEach" &&
    fresh p item && fresh p index && item != index && item != out && index != out)
  let ctx : Context := ⟨typed, fuel, p, init, out, ret, index⟩
  let inside ← events ctx block
  _root_.guard (!inside.isEmpty)
  let before ← if earlier.isEmpty then some [] else
    commands ctx (earlier.reverse.flatMap fun line => line ++ [.punct 59])
  return (out, before, item, index, inside)

def read (typed : Bool) (text : List Nat) : Option File := do
  _root_.guard ((text.splitOnP lineEnd).all fun line =>
    ![61, 62].isPrefixOf (line.dropWhile space))
  let .word pub :: .word fn :: .word name :: .group 40 args :: tail ← items text | none
  _root_.guard (pub == letters "export" && fn == letters "function" && binding name &&
    !Effect.specName name)
  let p ← Sparse.Reader.parameters typed (args.splitOnP (Item.atCode 44))
  let .group 123 main :: .word fn2 :: .word specName :: .group 40 specArgs :: rest ←
    outputType typed tail | none
  _root_.guard (fn2 == letters "function" && specName == name ++ Effect.ensures)
  let parts := specArgs.splitOnP (Item.atCode 44)
  let q ← Sparse.Reader.parameters typed parts.dropLast
  let .word result :: annotation ← parts.getLast? | none
  let [] ← outputType typed annotation | none
  _root_.guard (fresh q result)
  let [.group 123 post] ← AsyncFunctions.Reader.annotation typed false rest | none
  let (out, before, item, index, guarded) ← body typed text.length p main
  if h : sorted 0 guarded = true then
    let spec ← contract text.length q result post
    return ⟨name, p, out, before, item, index, guarded, h, q, result, spec⟩
  else none

end Reader

def readTS := Reader.read true
def readJS := Reader.read false

def Corresponds (ts js : List Nat) (f : File) : Prop :=
  readTS ts = some f ∧ readJS js = some f

def readPair (ts js : List Nat) : Option File := do
  let f ← readTS ts
  let g ← readJS js
  if f = g then some f else none

def check (ts js : List Nat) (xs : List Int) (v : Int) (key : JSNumber) : Option Bool := do
  _root_.guard (NativeArray.valid xs)
  return (← readPair ts js).judge xs v key

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ xs : List Int, xs.length < NativeArray.limit →
    ∀ v key, f.Meets xs v key

variable {ts js : List Nat} {f : File}

theorem readPair_iff : readPair ts js = some f ↔ Corresponds ts js f := by
  constructor
  · intro found
    obtain ⟨a, source, tail⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨b, target, tail⟩ := Option.bind_eq_some_iff.mp tail
    split at tail
    · subst b
      cases tail
      exact ⟨source, target⟩
    · contradiction
  · intro pair
    simp [readPair, pair.1, pair.2]

theorem Corresponds.correct (pair : Corresponds ts js f) :
    ProgramCorrect ts js ↔ ∀ xs : List Int, xs.length < NativeArray.limit →
      ∀ v key, f.judge xs v key = true := by
  constructor
  · rintro ⟨g, other, proof⟩ xs legal v key
    obtain rfl : g = f := Option.some.inj (other.1.symm.trans pair.1)
    exact (g.judge_iff legal v key).mpr (proof xs legal v key)
  · intro proof
    exact ⟨f, pair, fun xs legal v key => (f.judge_iff legal v key).mp (proof xs legal v key)⟩

theorem characterize (parsed : readPair ts js = some f) :
    ProgramCorrect ts js ↔
      ∀ (length : Nat) (x : JSNumber) (old v : Int), length < NativeArray.limit →
        f.symbolic length (.numeric x) old v = true :=
  (readPair_iff.mp parsed).correct.trans f.characterize

theorem verify (parsed : readPair ts js = some f)
    (step : ∀ (length : Nat) (k : Key) (old v : Int), length < NativeArray.limit →
      f.symbolic length k old v = true) : ProgramCorrect ts js :=
  (characterize parsed).mpr fun length _ old v => step length _ old v

theorem program_iff :
    ProgramCorrect ts js ↔ ∀ xs : List Int, xs.length < NativeArray.limit →
      ∀ v key, check ts js xs v key = some true := by
  constructor
  · rintro ⟨file, pair, proof⟩ xs legal v key
    have ok := pair.correct.mp ⟨file, pair, proof⟩ xs legal v key
    simp [check, readPair_iff.mpr pair, _root_.guard, ok, legal]
  · intro accepted
    have empty := accepted [] (by decide) 0 .nan
    have parse : (readPair ts js).isSome = true := by
      cases h : readPair ts js <;> simp [check, h, _root_.guard] at empty ⊢
    obtain ⟨file, parsed⟩ := Option.isSome_iff_exists.mp parse
    apply (readPair_iff.mp parsed).correct.mpr
    intro xs legal v key
    simpa [check, parsed, _root_.guard, legal] using accepted xs legal v key

theorem failed_at (xs : List Int) (v : Int) (key : JSNumber)
    (failed : check ts js xs v key = some false) : ¬ ProgramCorrect ts js := by
  intro proof
  by_cases legal : xs.length < NativeArray.limit
  · rw [program_iff.mp proof xs legal v key] at failed
    contradiction
  · simp [check, _root_.guard, legal] at failed
    cases failed

-- One fixed output satisfies the length, presence and value checks for
-- *all* Number keys, including NaN, fractions and either signed zero.
theorem Corresponds.all_keys (pair : Corresponds ts js f) (proof : ProgramCorrect ts js)
    (xs : List Int) (legal : xs.length < NativeArray.limit) (v : Int) :
    ∃ t, f.execute xs v = done t ∧ Ordinary t ∧ ∀ x,
      t.inspect (.numeric x) = some (f.typed xs v x) ∧ f.spec.run (copy xs) v x t = true := by
  obtain ⟨t, ran, ok, obs⟩ := f.exact legal v
  refine ⟨t, ran, ok, ?_⟩
  intro x
  have checked := pair.correct.mp proof xs legal v x
  rw [File.judge, ← f.agrees legal, ran] at checked
  exact ⟨(obs x).1.inspect, checked⟩

theorem Corresponds.execution (pair : Corresponds ts js f) (xs : List Int)
    (legal : xs.length < NativeArray.limit) (v : Int) (x : JSNumber) :
    (readTS ts).map (fun source => source.typed xs v x) =
    (readJS js).bind (fun target => target.output xs v x) := by
  obtain ⟨_, _, _, observations⟩ := f.exact legal v
  rw [pair.1, pair.2]
  exact (observations x).2.1.symm

end ECMA.Arrays.Sparse.ForEach
