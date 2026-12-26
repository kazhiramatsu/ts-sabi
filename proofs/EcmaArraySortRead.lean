import EcmaArraySortFile
import AsyncRead
import EffectRead
import SourceTemplate

/- Parse both source modules independently. Accept direct toSorted and
   sort on a fresh spread. A strict comparator must compute the same
   projection in all four operand positions. Only arithmetic on bigint
   inputs and a captured bigint is allowed. No callbacks can mutate the
   source or consult an ambient binding. Decimal Number literals are
   reserved for the three comparator return values. -/
namespace ECMA.Arrays.Sort
open Source

namespace Reader

private def clean : Token → Bool
  | .word [48] | .word [49] => true
  | t => AsyncFunctions.Reader.clean t

private def binding := Effect.Reader.binding

-- Source.group preserves gaps across strict equality and arrows. Also
-- protect comparison operators and the spread token, since the scalar
-- expression reader sees individual <, >, = and . characters.
private def adjacent : List Nat → Bool
  | [] => true
  | c :: cs =>
    (if c == 60 || c == 62 || c == 46 then
      let rest := cs.dropWhile space
      !(cs.head?.any space && rest.head? == some (if c == 46 then 46 else 61))
    else true) && adjacent cs

private def items (text : List Nat) : Option (List Item) := do
  _root_.guard (text.all fun c => c < 128 && ![0, 34, 35, 39, 47, 92, 96].contains c)
  -- No line terminator may appear before the arrow of an ArrowFunction.
  _root_.guard ((text.splitOnP lineEnd).all fun line =>
    ![61, 62].isPrefixOf (line.dropWhile space))
  _root_.guard (adjacent text)
  let raw ← Template.lex text
  _root_.guard (raw.all clean)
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

private def fresh (outer : List Ident) (item : Ident) : Bool :=
  binding item && !outer.contains item

private def two (outer : List Ident) (a b : Ident) :=
  fresh outer a && fresh outer b && a != b

private def projection (item : Ident) (capture : Option Ident) :
    Scalar.Expr → Option Indexed.Formula
  | .grouped e => projection item capture e
  | .var name => do
    if name == item then return .input
    _root_.guard (some name == capture)
    return .capture
  | .big n => some (.literal n)
  | .neg e => (projection item capture e).map .neg
  | .binary .add l r => do return .add (← projection item capture l) (← projection item capture r)
  | .binary .sub l r => do return .sub (← projection item capture l) (← projection item capture r)
  | .binary .mul l r => do return .mul (← projection item capture l) (← projection item capture r)
  | _ => none

private def unitSign (e : Scalar.Expr) : Option Bool :=
  match e.ungroup with
  | .natural _ 1 => some false
  | .neg (.natural _ 1) => some true
  | _ => none

private def comparator (a b : Ident) (capture : Option Ident) (e : Scalar.Expr) : Option Key := do
  let .branch lt neg rest := e.ungroup | none
  let .branch gt pos zero := rest.ungroup | none
  let .natural _ 0 := zero.ungroup | none
  let descending ← unitSign pos
  _root_.guard ((← unitSign neg) != descending)
  let .binary .lt l r := lt.ungroup | none
  let .binary .gt l' r' := gt.ungroup | none
  let formula ← projection a capture l
  _root_.guard ((← projection b capture r) = formula)
  _root_.guard ((← projection a capture l') = formula)
  _root_.guard ((← projection b capture r') = formula)
  return ⟨formula, descending⟩

private def implementation (array : Ident) (capture : Option Ident) (e : Scalar.Expr) :
    Option (Bool × Key × Ident × Ident) := do
  let .call (.field receiver method) (.argsCons (.callback a b body) .argsNil) := e.ungroup | none
  _root_.guard (two (array :: capture.toList) a b)
  let viaSpread ← match receiver.ungroup with
    | .var source => do
      _root_.guard (source == array && method == letters "toSorted")
      pure false
    | .array (.argsCons (.spread (.var source)) .argsNil) => do
      _root_.guard (source == array && method == letters "sort")
      pure true
    | _ => none
  return (viaSpread, ← comparator a b capture body, a, b)

private def lengthOf (array : Ident) : Scalar.Expr → Bool
  | .field (.var name) key => name == array && key == letters "length"
  | _ => false

private def each (array : Ident) (e : Scalar.Expr) : Option (Ident × Ident × Scalar.Expr) := do
  let .call (.field (.var source) key) (.argsCons (.callback item index body) .argsNil) :=
    e.ungroup | none
  _root_.guard (source == array && key == letters "every")
  return (item, index, body)

private def order (outer : List Ident) (result : Ident) (capture : Option Ident) (e : Scalar.Expr) :
    Option (Key × Ident × Ident × Ident × Ident) := do
  let (x,i,row) ← each result e
  let (y,j,body) ← each result row
  _root_.guard (two outer x i && two (x :: i :: outer) y j)
  let .binary .orOp skip compare := body.ungroup | none
  let .binary .ge (.var l) (.var r) := skip.ungroup | none
  _root_.guard (i == l && j == r)
  let .binary op first second := compare.ungroup | none
  _root_.guard (op == .le || op == .ge)
  let formula ← projection x capture first
  _root_.guard ((← projection y capture second) = formula)
  return (⟨formula, op == .ge⟩, x, i, y, j)

private def count (outer : List Ident) (array item : Ident) (e : Scalar.Expr) : Option Ident := do
  let .field target size := e.ungroup | none
  _root_.guard (size == letters "length")
  let .call (.field (.var source) key) (.argsCons (.callback other [] body) .argsNil) :=
    target.ungroup | none
  _root_.guard (source == array && key == letters "filter" && fresh (item :: outer) other)
  let .binary .eq (.var a) (.var b) := body.ungroup | none
  _root_.guard (a == other && b == item)
  return other

private def counts (outer : List Ident) (xs result : Ident) (e : Scalar.Expr) :
    Option (Ident × Ident × Ident) := do
  let (item, [], body) ← each xs e | none
  _root_.guard (fresh outer item)
  let .binary .eq l r := body.ungroup | none
  return (item, ← count outer xs item l, ← count outer result item r)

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
  let (viaSpread, comparison, cmpParams) ← implementation array capture (← returned text.length main)
  let .binary .andOp first frequencies := (← returned text.length post).ungroup | none
  let .binary .andOp length rows := first.ungroup | none
  let .binary .eq l r := length.ungroup | none
  _root_.guard (lengthOf result l.ungroup && lengthOf postArray r.ungroup)
  let outer := postArray :: result :: postCapture.toList
  let (key, orderParams) ← order outer result postCapture rows
  let names ← counts outer postArray result frequencies
  return ⟨name, array, capture, viaSpread, comparison, cmpParams,
    postArray, postCapture, result, key, orderParams, names⟩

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
    ∀ c : Int, ∃ y, f.output xs c = some y ∧ f.checked xs c y = some true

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
    ProgramCorrect ts js ↔ f.monotone :=
  (readPair_iff.mp parsed).correct.trans f.characterize

theorem verify (parsed : readPair ts js = some f)
    (step : ∀ c x y, f.rank c x ≤ f.rank c y → f.expected c x ≤ f.expected c y) :
    ProgramCorrect ts js := (characterize parsed).mpr step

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
    (f.typed xs c).execute = .ok (f.sortedValues xs c) ∧ f.output xs c = some (f.sortedValues xs c) ∧
    (f.post xs c (f.sortedValues xs c)).execute = .ok true ∧
    f.checked xs c (f.sortedValues xs c) = some true := by
  have ok := (f.test_iff c).mpr ⟨(f.sorted xs c).permutation,
    (f.correct_iff c legal).mp (pair.correct.mp proof xs legal c)⟩
  obtain ⟨checked, typed⟩ := f.checks c legal ((f.sorted xs c).length ▸ legal)
  rw [ok] at checked typed
  exact ⟨Term.execute_ret _, f.executes c legal, typed, checked⟩

theorem Corresponds.execution (pair : Corresponds ts js f) (xs : List Int)
    (legal : xs.length < NativeArray.limit) (c : Int) :
    (readTS ts).map (fun source => (source.typed xs c).execute.toOption) =
    (readJS js).map (fun target => target.output xs c) := by
  rw [pair.1, pair.2, Option.map_some, Option.map_some, f.executes c legal, File.typed, Term.execute_ret]
  rfl

theorem Corresponds.stable (pair : Corresponds ts js f) (xs : List Int)
    (legal : xs.length < NativeArray.limit) (c r : Int) :
    ∃ ys, (readJS js).bind (fun target => target.output xs c) = some ys ∧
      ys.filter (fun x => f.rank c x == r) = xs.filter (fun x => f.rank c x == r) := by
  rw [pair.2, Option.bind_some]
  exact ⟨_, f.executes c legal, (f.sorted xs c).stable r⟩

theorem Corresponds.counterexample (pair : Corresponds ts js f)
    (c x y : Int) (le : f.rank c x ≤ f.rank c y)
    (bad : f.expected c y < f.expected c x) :
    f.output [x,y] c = some [x,y] ∧ check ts js [x,y] c = some false := by
  obtain ⟨out, rejected⟩ := f.counterexample c x y le bad
  refine ⟨out, ?_⟩
  simp [check, _root_.guard, NativeArray.valid, NativeArray.limit, readPair_iff.mpr pair, rejected]

theorem check_pair (parsed : readPair ts js = some f) (c x y : Int)
    (le : f.rank c x ≤ f.rank c y) (bad : f.expected c y < f.expected c x) :
    check ts js [x,y] c = some false :=
  ((readPair_iff.mp parsed).counterexample c x y le bad).2

theorem returned (parsed : readPair ts js = some f) {xs ys : List Int} {c : Int}
    (valid : xs.length < NativeArray.limit) (correct : Sorted (f.rank c) xs ys) :
    (readPair ts js).bind (fun g => g.output xs c) = some ys := by
  rw [parsed, Option.bind_some]
  exact (Method.spec _ _ _ valid).mpr correct

end ECMA.Arrays.Sort
