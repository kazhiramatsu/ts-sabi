import EcmaArraySearchContract
import AsyncRead
import EffectRead
import SourceTemplate

/- Read two complete modules independently. A function has a readonly
   bigint array and optionally a bigint captured by a single expression
   arrow. The private postcondition compares the boolean result to
   another query. Numeric literals other than 0 and 1, comments, quoted
   text, mutable callbacks and custom receivers are outside the grammar. -/
namespace ECMA.Arrays.Search
open Source

namespace Reader

private def items (text : List Nat) : Option (List Item) := do
  _root_.guard (text.all fun c => c < 128 && ![0, 34, 35, 39, 47, 92, 96].contains c)
  -- No line terminator may appear before the arrow of an ArrowFunction.
  _root_.guard ((text.splitOnP lineEnd).all fun line =>
    ![61, 62].isPrefixOf (line.dropWhile space))
  let raw ← Template.lex text
  _root_.guard (raw.all fun
    | .word [48] | .word [49] => true
    | token => AsyncFunctions.Reader.clean token)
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

private def inputs (typed : Bool) : List (List Item) → Option (Ident × Option Ident)
  | [raw] => do return (← arrayArgument typed raw, none)
  | [raw, second] => do
    let array ← arrayArgument typed raw
    let value ← AsyncFunctions.Reader.parameter typed second
    _root_.guard (value != array)
    return (array, some value)
  | _ => none

private def returned (fuel : Nat) : List Item → Option Scalar.Expr
  | .word keyword :: items => do
    _root_.guard (keyword == letters "return")
    let (value, rest) ← Scalar.parse fuel 1 items
    match rest with
    | [] | [.punct 59] => return value
    | _ => none
  | _ => none

private def booleanParam (typed : Bool) : List Item → Option Ident
  | .word name :: tail => do
    _root_.guard (Effect.Reader.binding name)
    let [] ← AsyncFunctions.Reader.annotation typed false tail | none
    return name
  | _ => none

private def method (name : Ident) (test : Option (Scalar.Binary × Scalar.Expr)) :
    Option (Method × Bool) := do
  if test.isNone then
    if name == letters "every" then return (.every, false)
    _root_.guard (name == letters "some")
    return (.someIn, false)
  let (op, rhs) ← test
  if name == letters "find" || name == letters "findLast" then
    let .var undef := rhs.ungroup | none
    _root_.guard (undef == letters "undefined" && (op == .eq || op == .ne))
    return (.defined (name == letters "findLast"), op == .eq)
  _root_.guard (name == letters "findIndex" || name == letters "findLastIndex")
  let last := name == letters "findLastIndex"
  match op, rhs.ungroup with
  | .ge, .natural _ 0 => return (.index last .nonnegative, false)
  | .lt, .natural _ 0 => return (.index last .negative, false)
  | .eq, .neg (.natural _ 1) => return (.index last .sentinel, false)
  | .ne, .neg (.natural _ 1) => return (.index last .different, false)
  | _, _ => none

private def call (array : Ident) (capture : Option Ident) (inverted : Bool)
    (expr : Scalar.Expr) (test : Option (Scalar.Binary × Scalar.Expr)) : Option Query := do
  let .call (.field (.var xs) key) (.argsCons (.callback item [] body) .argsNil) :=
    expr.ungroup | none
  _root_.guard (xs == array && Effect.Reader.binding item && item != array && some item != capture)
  let (kind, flip) ← method key test
  let p ← AsyncFunctions.Reader.condition (item :: capture.toList) body
  return ⟨kind, inverted != flip, item, p⟩

private def query (array : Ident) (capture : Option Ident) (inverted : Bool) :
    Scalar.Expr → Option Query
  | .grouped e => query array capture inverted e
  | .not e => query array capture (!inverted) e
  | .binary op left right => call array capture inverted left (some (op, right))
  | e => call array capture inverted e none

def read (typed : Bool) (text : List Nat) : Option File := do
  let .word pub :: .word fn :: .word name :: .group 40 params :: after ← items text | none
  _root_.guard (pub == letters "export" && fn == letters "function" &&
    Effect.Reader.binding name && !Effect.specName name)
  let (array, capture) ← inputs typed (params.splitOnP (Item.atCode 44))
  let .group 123 main :: .word postFn :: .word postName :: .group 40 args :: tail ←
    AsyncFunctions.Reader.annotation typed false after | none
  _root_.guard (postFn == letters "function" && postName == name ++ Effect.ensures)
  let postArgs := args.splitOnP (Item.atCode 44)
  let (postArray, postCapture) ← inputs typed postArgs.dropLast
  _root_.guard (capture.isSome == postCapture.isSome)
  let result ← booleanParam typed (← postArgs.getLast?)
  _root_.guard (postArray != result && postCapture != some result)
  let [.group 123 post] ← AsyncFunctions.Reader.annotation typed false tail | none
  let body ← query array capture false (← returned text.length main)
  let .binary .eq (.var out) expected := (← returned text.length post).ungroup | none
  _root_.guard (out == result)
  let spec ← query postArray postCapture false expected
  return ⟨name, array, capture, body, postArray, postCapture, result, spec⟩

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

theorem characterize (parsed : readPair ts js = some f) :
    ProgramCorrect ts js ↔
    f.body.miss = f.spec.miss ∧ ∀ c x, f.test c x = f.expected c x :=
  (readPair_iff.mp parsed).correct.trans f.characterize

theorem verify (parsed : readPair ts js = some f)
    (empty : f.body.miss = f.spec.miss) (step : ∀ c x, f.test c x = f.expected c x) :
    ProgramCorrect ts js := (characterize parsed).mpr ⟨empty, step⟩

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
  simp only [Option.map_some, File.output, File.typed, File.execute,
    Query.typed_executes, Query.executes]
  rfl

end ECMA.Arrays.Search
