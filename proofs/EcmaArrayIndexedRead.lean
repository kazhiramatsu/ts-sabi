import EcmaArrayIndexedPipeline
import AsyncRead
import EffectRead
import SourceTemplate

/- Independently parse one array-producing function and its pointwise
   postcondition. Map callbacks may use the item and BigInt(i). The spec
   may read the original only as xs[i] at every's current index. All
   names are lexical. No source binding may shadow the BigInt intrinsic. -/
namespace ECMA.Arrays.Indexed
open Source

namespace Reader

private def binding (name : Ident) : Bool := Effect.Reader.binding name && name != letters "BigInt"

private def items (text : List Nat) : Option (List Item) := do
  _root_.guard (text.all fun c => c < 128 && ![0, 34, 35, 39, 47, 92, 96].contains c)
  -- No line terminator may appear before the arrow of an ArrowFunction.
  _root_.guard ((text.splitOnP lineEnd).all fun line =>
    ![61, 62].isPrefixOf (line.dropWhile space))
  let raw ← Template.lex text
  _root_.guard (raw.all AsyncFunctions.Reader.clean)
  group [] [] raw

private def arrayArgument (typed : Bool) : List Item → Option Ident
  | .word name :: tail => do
    _root_.guard (binding name)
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
    _root_.guard (value != array && binding value)
    return (array, some value)
  | _ => none

private def annotation (typed : Bool) (ts : List Item) : Option (List Item) := do
  if !typed then return ts
  let .punct 58 :: .word ro :: .word ty :: .group 91 [] :: rest := ts | none
  _root_.guard (ro == letters "readonly" && ty == letters "bigint")
  return rest

private def returned (fuel : Nat) : List Item → Option Scalar.Expr
  | .word keyword :: items => do
    _root_.guard (keyword == letters "return")
    let (value, rest) ← Scalar.parse fuel 1 items
    match rest with
    | [] | [.punct 59] => return value
    | _ => none
  | _ => none

private def comparison : Scalar.Binary → Option AsyncFunctions.Comparison
  | .eq => some .eq
  | .ne => some .ne
  | .lt => some .lt
  | .le => some .le
  | .gt => some .gt
  | .ge => some .ge
  | _ => none

private structure Scope where
  item : Option Ident
  source : Option Ident
  position : Option Ident
  capture : Option Ident

private def expression (scope : Scope) : Scalar.Expr → Option Formula
  | .grouped e => expression scope e
  | .var name => do
    if some name == scope.item then return .input
    _root_.guard (some name == scope.capture)
    return .capture
  | .access (.var source) (.var index) => do
    _root_.guard (some source == scope.source && some index == scope.position)
    return .input
  | .call (.var convert) (.argsCons (.var index) .argsNil) => do
    _root_.guard (convert == letters "BigInt" && some index == scope.position)
    return .position
  | .big n => some (.literal n)
  | .neg e => (expression scope e).map .neg
  | .binary .add l r => do return .add (← expression scope l) (← expression scope r)
  | .binary .sub l r => do return .sub (← expression scope l) (← expression scope r)
  | .binary .mul l r => do return .mul (← expression scope l) (← expression scope r)
  | .branch (.binary op l r) t e | .branch (.grouped (.binary op l r)) t e => do
    return .branch (← comparison op) (← expression scope l) (← expression scope r)
      (← expression scope t) (← expression scope e)
  | _ => none

private def stages (array : Ident) (capture : Option Ident) :
    Scalar.Expr → List Stage → Option (List Stage)
  | .grouped e, later => stages array capture e later
  | .var xs, later => if xs == array && !later.isEmpty then some later else none
  | .call (.field receiver key) (.argsCons (.callback item position body) .argsNil), later => do
    _root_.guard (key == letters "map" && binding item && some item != capture && item != array)
    let index := if position.isEmpty then none else some position
    _root_.guard (index.all fun i => binding i && i != array && i != item && some i != capture)
    let rhs ← expression ⟨some item, none, index, capture⟩ body
    stages array capture receiver (⟨item, index, rhs⟩ :: later)
  | _, _ => none

private def lengthOf (array : Ident) : Scalar.Expr → Bool
  | .field (.var name) key => name == array && key == letters "length"
  | _ => false

private def specification (xs result : Ident) (capture : Option Ident) (e : Scalar.Expr) :
    Option (Ident × Ident × Formula) := do
  let .binary .andOp left right := e.ungroup | none
  let .binary .eq l r := left.ungroup | none
  _root_.guard (lengthOf result l.ungroup && lengthOf xs r.ungroup)
  let .call (.field (.var target) key) (.argsCons (.callback item index body) .argsNil) :=
    right.ungroup | none
  _root_.guard (target == result && key == letters "every" && binding item && binding index &&
    item != index && item != result && index != result && item != xs && index != xs &&
    some item != capture && some index != capture)
  let .binary .eq (.var out) expected := body.ungroup | none
  _root_.guard (out == item)
  let rhs ← expression ⟨none, some xs, some index, capture⟩ expected
  return (item, index, rhs)

def read (typed : Bool) (text : List Nat) : Option File := do
  let .word pub :: .word fn :: .word name :: .group 40 params :: after ← items text | none
  _root_.guard (pub == letters "export" && fn == letters "function" &&
    binding name && !Effect.specName name)
  let (array, capture) ← inputs typed (params.splitOnP (Item.atCode 44))
  let .group 123 main :: .word postFn :: .word postName :: .group 40 args :: tail ←
    annotation typed after | none
  _root_.guard (postFn == letters "function" && postName == name ++ Effect.ensures)
  let postArgs := args.splitOnP (Item.atCode 44)
  let (postArray, postCapture) ← inputs typed postArgs.dropLast
  _root_.guard (capture.isSome == postCapture.isSome)
  let result ← arrayArgument typed (← postArgs.getLast?)
  _root_.guard (postArray != result && postCapture != some result)
  let [.group 123 post] ← AsyncFunctions.Reader.annotation typed false tail | none
  let body ← stages array capture (← returned text.length main) []
  let (item, index, spec) ← specification postArray result postCapture (← returned text.length post)
  return ⟨name, array, capture, body, postArray, postCapture, result, item, index, spec⟩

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
    ∀ c : Int, ∃ y, f.execute xs c = .ok y ∧ f.checked xs c y = .ok true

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
    ProgramCorrect ts js ↔ ∀ (c : Int) (i : Nat) (x : Int),
      i + 1 < NativeArray.limit → f.test c i x = f.expected c i x :=
  (readPair_iff.mp parsed).correct.trans f.characterize

theorem verify (parsed : readPair ts js = some f)
    (step : ∀ c i x, f.test c i x = f.expected c i x) : ProgramCorrect ts js :=
  (characterize parsed).mpr fun c i x _ => step c i x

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
    ∃ ys, (f.typed xs c).execute = .ok ys ∧ f.execute xs c = .ok ys ∧
      (f.post xs c ys).execute = .ok true ∧ f.checked xs c ys = .ok true := by
  obtain ⟨ys, typed, out, _, agreement⟩ := f.agrees c legal
  obtain ⟨zs, same, ok⟩ := (f.judge_iff xs c).mp (pair.correct.mp proof xs legal c)
  obtain rfl := Except.ok.inj (out.symm.trans same)
  exact ⟨ys, typed, out, (agreement true).mpr ok, ok⟩

theorem Corresponds.execution (pair : Corresponds ts js f) (xs : List Int)
    (legal : xs.length < NativeArray.limit) (c : Int) :
    (readTS ts).map (fun source => (source.typed xs c).execute.toOption) =
    (readJS js).map (fun target => target.output xs c) := by
  rw [pair.1, pair.2]
  simp only [Option.map_some, File.output, f.typed_executes c legal, f.executes c legal]
  rfl

end ECMA.Arrays.Indexed
