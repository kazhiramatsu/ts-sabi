import EcmaArrayMethodsPipeline
import AsyncRead
import EffectRead
import SourceTemplate

/- One exported function over a dense readonly bigint array with an
   optional captured bigint. Its body ends in a seeded reduce after any
   number of map and filter calls. The private postcondition compares
   the result to an independently written reduce on the original array.
   Arrow expressions may use only their parameters and the capture. -/
namespace ECMA.Arrays.Methods
open Source

namespace Reader

def items (text : List Nat) : Option (List Item) := do
  _root_.guard (text.all fun c => c < 128 && ![0, 34, 35, 39, 47, 92, 96].contains c)
  -- No line terminator may appear before the arrow of an ArrowFunction.
  _root_.guard ((text.splitOnP lineEnd).all fun line =>
    ![61, 62].isPrefixOf (line.dropWhile space))
  let raw ← Template.lex text
  _root_.guard (raw.all AsyncFunctions.Reader.clean)
  group [] [] raw

private def arrayArgument (typed : Bool) : List Item → Option Ident
  | .word name :: tail => do
    _root_.guard (Effect.Reader.binding name)
    if typed then
      let [.punct 58, .word ro, .word elem, .group 91 []] := tail | none
      _root_.guard (ro == letters "readonly" && elem == letters "bigint")
    else _root_.guard tail.isEmpty
    return name
  | _ => none

def inputs (typed : Bool) : List (List Item) → Option (Ident × Option Ident)
  | [raw] => do return (← arrayArgument typed raw, none)
  | [raw, second] => do
    let array ← arrayArgument typed raw
    let value ← AsyncFunctions.Reader.parameter typed second
    _root_.guard (value != array)
    return (array, some value)
  | _ => none

private def annotation (typed : Bool) (ts : List Item) : Option (List Item) := do
  if !typed then return ts
  let .punct 58 :: .word ty :: rest := ts | none
  _root_.guard (ty == letters "bigint")
  return rest

def returned (fuel : Nat) : List Item → Option Scalar.Expr
  | .word keyword :: items => do
    _root_.guard (keyword == letters "return")
    let (value, rest) ← Scalar.parse fuel 1 items
    match rest with
    | [] | [.punct 59] => return value
    | _ => none
  | _ => none

def expression (names : List Ident) : Scalar.Expr → Option Expression
  | .grouped e => expression names e
  | .branch test yes no => do
    return .branch (← AsyncFunctions.Reader.condition names test)
      (← expression names yes) (← expression names no)
  | e => do return .arithmetic (← AsyncFunctions.Reader.arithmetic names e)

def binder (array : Ident) (captures : List Ident) (param : Ident) : Bool :=
  Effect.Reader.binding param && param != array && !captures.contains param

private def stages (array : Ident) (captures : List Ident) :
    Scalar.Expr → List Stage → Option (List Stage)
  | .grouped e, later => stages array captures e later
  | .var xs, later => if xs == array then some later else none
  | .call (.field receiver key) (.argsCons (.callback item [] body) .argsNil), later => do
    _root_.guard (binder array captures item)
    let stage ← if key == letters "map" then
        some (Stage.map item (← expression (item :: captures) body))
      else do
        _root_.guard (key == letters "filter")
        some (Stage.filter item (← AsyncFunctions.Reader.condition (item :: captures) body))
    stages array captures receiver (stage :: later)
  | _, _ => none

def reduceCall (array : Ident) (captured : Option Ident) (value : Scalar.Expr) :
    Option (List Stage × Fold) := do
  let .call (.field receiver method)
      (.argsCons (.callback acc item rhs) (.argsCons seed .argsNil)) := value.ungroup | none
  let captures := captured.toList
  _root_.guard (method == letters "reduce" && binder array captures acc &&
    binder array captures item && acc != item)
  let initial ← AsyncFunctions.Reader.arithmetic captures seed
  let step ← expression (acc :: item :: captures) rhs
  return (← stages array captures receiver [], ⟨acc, item, initial, step⟩)

def read (typed : Bool) (text : List Nat) : Option File := do
  let .word pub :: .word fn :: .word name :: .group 40 params :: after ← items text | none
  _root_.guard (pub == letters "export" && fn == letters "function" &&
    Effect.Reader.binding name && !Effect.specName name)
  let (array, capture) ← inputs typed (params.splitOnP (Item.atCode 44))
  let .group 123 main :: .word postFn :: .word postName :: .group 40 args :: tail ←
    annotation typed after | none
  _root_.guard (postFn == letters "function" && postName == name ++ Effect.ensures)
  let postArgs := args.splitOnP (Item.atCode 44)
  let (postArray, postCapture) ← inputs typed postArgs.dropLast
  _root_.guard (capture.isSome == postCapture.isSome)
  let result ← AsyncFunctions.Reader.parameter typed (← postArgs.getLast?)
  _root_.guard (postArray != result && postCapture != some result)
  let [.group 123 post] ← AsyncFunctions.Reader.annotation typed false tail | none
  let (pipeline, body) ← reduceCall array capture (← returned text.length main)
  let .binary .eq (.var out) expected := (← returned text.length post).ungroup | none
  _root_.guard (out == result)
  let ([], spec) ← reduceCall postArray postCapture expected | none
  return ⟨name, array, capture, pipeline, body, postArray, postCapture, result, spec⟩

end Reader

def readTS := Reader.read true
def readJS := Reader.read false

def Corresponds (ts js : List Nat) (f : File) : Prop :=
  readTS ts = some f ∧ readJS js = some f

def readPair (ts js : List Nat) : Option File := do
  let f ← readTS ts
  let g ← readJS js
  if f = g then some f else none

def check (ts js : List Nat) (xs : List Int) (capture : Int) : Option Bool := do
  _root_.guard (NativeArray.valid xs)
  return (← readPair ts js).judge xs capture

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ xs : List Int, xs.length < NativeArray.limit →
    ∀ c : Int, ∃ y, f.execute xs c = .ok y ∧ (f.post xs c y).execute = .ok true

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
      ∀ c : Int, f.judge xs c = true := by
  constructor
  · rintro ⟨g, other, proof⟩ xs legal c
    obtain rfl : g = f := Option.some.inj (other.1.symm.trans pair.1)
    exact (g.judge_iff xs c).mpr (proof xs legal c)
  · intro proof
    exact ⟨f, pair, fun xs legal c => (f.judge_iff xs c).mp (proof xs legal c)⟩

theorem verify (parsed : readPair ts js = some f)
    (initial : ∀ c, f.initial c = f.expectedInitial c)
    (step : ∀ c a x, f.step c a x = f.expectedStep c a x) : ProgramCorrect ts js := by
  apply (readPair_iff.mp parsed).correct.mpr
  exact fun xs _ c => f.conforms initial step xs c

theorem program_iff :
    ProgramCorrect ts js ↔
      ∀ xs : List Int, xs.length < NativeArray.limit → ∀ c : Int, check ts js xs c = some true := by
  constructor
  · rintro ⟨file, pair, proof⟩ xs legal c
    have ok := pair.correct.mp ⟨file, pair, proof⟩ xs legal c
    simp [check, readPair_iff.mpr pair, _root_.guard, ok, legal]
  · intro accepted
    have empty := accepted [] (by decide) 0
    have parse : (readPair ts js).isSome = true := by
      cases h : readPair ts js <;> simp [check, h, _root_.guard] at empty ⊢
    obtain ⟨file, parsed⟩ := Option.isSome_iff_exists.mp parse
    apply (readPair_iff.mp parsed).correct.mpr
    intro xs legal c
    simpa [check, parsed, _root_.guard, legal] using accepted xs legal c

theorem failed_at (xs : List Int) (capture : Int)
    (failed : check ts js xs capture = some false) : ¬ ProgramCorrect ts js := by
  intro proof
  by_cases legal : xs.length < NativeArray.limit
  · rw [program_iff.mp proof xs legal capture] at failed
    contradiction
  · simp [check, _root_.guard, legal] at failed
    cases failed

-- The implementation is evaluated through two different interpreters.
-- The initialized reducer in the postcondition is run on the original
-- array, even when the implementation filtered out every input.
theorem Corresponds.typed (pair : Corresponds ts js f) (proof : ProgramCorrect ts js)
    (xs : List Int) (legal : xs.length < NativeArray.limit) (c : Int) :
    ∃ y, (f.typed xs c).execute = .ok y ∧ f.execute xs c = .ok y ∧
      (f.post xs c y).execute = .ok true := by
  obtain ⟨y, out, ok⟩ := (f.judge_iff xs c).mp (pair.correct.mp proof xs legal c)
  exact ⟨y, (f.agrees xs c y).mpr out, out, ok⟩

theorem Corresponds.execution (pair : Corresponds ts js f) (xs : List Int) (c : Int) :
    (readTS ts).map (fun source => (source.typed xs c).execute.toOption) =
    (readJS js).map (fun target => target.output xs c) := by
  rw [pair.1, pair.2]
  simp only [Option.map_some, File.output, File.typed_executes, File.fuses]
  rfl

end ECMA.Arrays.Methods
