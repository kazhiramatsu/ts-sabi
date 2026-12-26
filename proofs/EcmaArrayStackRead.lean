import EcmaArrayStackContract
import AsyncRead
import EffectRead
import SourceTemplate

/- A fresh spread, one pop followed by one push, then return the copy.
   Both declarations are parsed independently. An optional last-element
   binding must use a nullish bigint default. Reads of the original
   array in every are restricted to the current index before the last. -/
namespace ECMA.Arrays.Sparse.Stack
open Source

namespace Reader

private def clean : Token → Bool
  | .word [48] | .word [49] => true
  | t => AsyncFunctions.Reader.clean t

private def binding := Effect.Reader.binding

-- Source.group preserves gaps across strict equality and arrows. Also
-- protect ?? and the spread token, since the scalar
-- expression reader sees individual ? and . characters.
private def adjacent : List Nat → Bool
  | [] => true
  | c :: cs =>
    (if c == 63 || c == 46 then
      let rest := cs.dropWhile space
      !(cs.head?.any space && rest.head? == some c)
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

private def projection (item : Option Ident) (capture : Option Ident) :
    Scalar.Expr → Option Indexed.Formula
  | .grouped e => projection item capture e
  | .var name => do
    if some name == item then return .input
    _root_.guard (some name == capture)
    return .capture
  | .big n => some (.literal n)
  | .neg e => (projection item capture e).map .neg
  | .binary .add l r => do return .add (← projection item capture l) (← projection item capture r)
  | .binary .sub l r => do return .sub (← projection item capture l) (← projection item capture r)
  | .binary .mul l r => do return .mul (← projection item capture l) (← projection item capture r)
  | _ => none

private def literal (e : Scalar.Expr) : Option Int :=
  match e.ungroup with
  | .big n => some n
  | .neg (.big n) => some (-n)
  | _ => none

private def popCall (target : Ident) (e : Scalar.Expr) : Bool :=
  match e.ungroup with
  | .call (.field (.var name) key) .argsNil => name == target && key == letters "pop"
  | _ => false

private def lastCall (source : Ident) (e : Scalar.Expr) : Bool :=
  match e.ungroup with
  | .call (.field (.var name) key) (.argsCons (.neg (.natural _ 1)) .argsNil) =>
    name == source && key == letters "at"
  | _ => false

private def statement (fuel : Nat) (ts : List Item) : Option (Scalar.Expr × List Item) := do
  let (e, .punct 59 :: rest) ← Scalar.parse fuel 1 ts | none
  return (e, rest)

private def declaration (fuel : Nat) (outer : List Ident) :
    List Item → Option (Ident × Scalar.Expr × List Item)
  | .word keyword :: .word name :: .punct 61 :: rest => do
    _root_.guard (keyword == letters "const" && fresh outer name)
    return (name, ← statement fuel rest)
  | _ => none

private def previous (fuel : Nat) (outer : List Ident) (source : Ident) (spec : Bool)
    (ts : List Item) : Option (Option Ident × Int × List Item) := do
  if ts.head?.any (Item.named "const") then
    let (old, e, rest) ← declaration fuel outer ts
    let .binary .coalesce read fallback := e.ungroup | none
    _root_.guard (if spec then lastCall source read else popCall source read)
    return (some old, ← literal fallback, rest)
  if spec then return (none, 0, ts)
  let (e, rest) ← statement fuel ts
  _root_.guard (popCall source e)
  return (none, 0, rest)

private def implementation (fuel : Nat) (xs : Ident) (capture : Option Ident)
    (ts : List Item) : Option (Ident × Option Ident × Int × Indexed.Formula) := do
  let outer := xs :: capture.toList
  let (target, e, rest) ← declaration fuel outer ts
  let .array (.argsCons (.spread (.var source)) .argsNil) := e.ungroup | none
  _root_.guard (source == xs)
  let (old, fallback, after) ← previous fuel (target :: outer) target false rest
  let (push, tail) ← statement fuel after
  let .call (.field (.var receiver) method) (.argsCons value .argsNil) := push.ungroup | none
  _root_.guard (receiver == target && method == letters "push")
  let .var result ← returned fuel tail | none
  _root_.guard (result == target)
  return (target, old, fallback, ← projection old capture value)

private def lengthOf (array : Ident) : Scalar.Expr → Bool
  | .field (.var name) key => name == array && key == letters "length"
  | _ => false

private def lengthSpec (xs result : Ident) (e : Scalar.Expr) : Option Unit := do
  let .binary .eq l r := e.ungroup | none
  _root_.guard (lengthOf result l.ungroup)
  let .branch cond (.natural _ 1) after := r.ungroup | none
  let .binary .eq len (.natural _ 0) := cond.ungroup | none
  _root_.guard (lengthOf xs len.ungroup && lengthOf xs after.ungroup)

private def specification (fuel : Nat) (xs result : Ident) (capture : Option Ident)
    (ts : List Item) : Option (Option Ident × Int × Ident × Ident × Indexed.Formula) := do
  let outer := xs :: result :: capture.toList
  let (old, fallback, tail) ← previous fuel outer xs true ts
  let .binary .andOp len rows := (← returned fuel tail).ungroup | none
  lengthSpec xs result len
  let .call (.field (.var source) method) (.argsCons (.callback item index body) .argsNil) :=
    rows.ungroup | none
  let names := outer ++ old.toList
  _root_.guard (source == result && method == letters "every" &&
    fresh names item && fresh (item :: names) index)
  let .branch cond last earlier := body.ungroup | none
  let .binary .eq (.var i) rhs := cond.ungroup | none
  let .binary .sub size (.natural _ 1) := rhs.ungroup | none
  _root_.guard (i == index && lengthOf result size.ungroup)
  let .binary .eq (.var y) expected := last.ungroup | none
  let .binary .eq (.var z) (.access (.var src) (.var j)) := earlier.ungroup | none
  _root_.guard (y == item && z == item && src == xs && j == index)
  return (old, fallback, item, index, ← projection old capture expected)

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
  let (target, old, fallback, rhs) ← implementation text.length array capture main
  let (postOld, specFallback, item, index, spec) ← specification text.length postArray result postCapture post
  return ⟨name, array, capture, target, old, fallback, rhs, postArray, postCapture, result,
    postOld, specFallback, item, index, spec⟩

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
    ProgramCorrect ts js ↔ (∀ c x, f.value c x = f.expected c x) ∧
      (∀ c, f.value c f.fallback = f.expected c f.specFallback) :=
  (readPair_iff.mp parsed).correct.trans f.characterize

theorem verify (parsed : readPair ts js = some f)
    (nonempty : ∀ c x, f.value c x = f.expected c x)
    (empty : ∀ c, f.value c f.fallback = f.expected c f.specFallback) :
    ProgramCorrect ts js := (characterize parsed).mpr ⟨nonempty,empty⟩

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
    ∃ ys, (f.typed xs c).execute = .ok ys ∧ f.output xs c = some ys ∧
      (f.post xs c ys).execute = .ok true ∧ f.checked xs c ys = some true := by
  have eq := (f.correct_iff c legal).mp (pair.correct.mp proof xs legal c)
  have good := (f.test_iff c).mpr (congrArg (rebuild xs) eq)
  obtain ⟨checked, typed⟩ := f.checks c legal (rebuilt_valid legal (f.newLast xs c))
  rw [good] at checked typed
  exact ⟨_, f.typed_executes c xs, f.returns c legal, typed, checked⟩

theorem Corresponds.execution (pair : Corresponds ts js f) (xs : List Int)
    (legal : xs.length < NativeArray.limit) (c : Int) :
    (readTS ts).map (fun source => (source.typed xs c).execute.toOption) =
    (readJS js).map (fun target => target.output xs c) := by
  rw [pair.1, pair.2, Option.map_some, Option.map_some, f.returns c legal, f.typed_executes]
  rfl

end ECMA.Arrays.Sparse.Stack
