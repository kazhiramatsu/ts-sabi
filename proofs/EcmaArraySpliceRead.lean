import EcmaArraySpliceFile
import AsyncRead
import EffectRead
import SourceTemplate

/- The implementation uses toSpliced or mutates a fresh spread with
   splice. The specification builds a reference array with two slice
   calls, then checks length and each indexed value. Both modules are
   parsed independently. Integer positions must be nonnegative decimal
   Number literals. The uint32 bounds make every admitted result legal. -/
namespace ECMA.Arrays.Sparse.Splice
open Source

namespace Reader

private def clean : Token → Bool
  | .word w => AsyncFunctions.Reader.clean (.word w) || w == [48] ||
      (w.head? != some 48 && w.all decimalDigit)
  | _ => true

private def binding := Effect.Reader.binding

-- Reject whitespace within a spread token.
private def adjacent : List Nat → Bool
  | [] => true
  | c :: cs =>
    (if c == 46 then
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

private def projection (capture : Option Ident) :
    Scalar.Expr → Option Indexed.Formula
  | .grouped e => projection capture e
  | .var name => do
    _root_.guard (some name == capture)
    return .capture
  | .big n => some (.literal n)
  | .neg e => (projection capture e).map .neg
  | .binary .add l r => do return .add (← projection capture l) (← projection capture r)
  | .binary .sub l r => do return .sub (← projection capture l) (← projection capture r)
  | .binary .mul l r => do return .mul (← projection capture l) (← projection capture r)
  | _ => none

private def statement (fuel : Nat) (ts : List Item) : Option (Scalar.Expr × List Item) := do
  let (e, .punct 59 :: rest) ← Scalar.parse fuel 1 ts | none
  return (e, rest)

private def declaration (fuel : Nat) (outer : List Ident) :
    List Item → Option (Ident × Scalar.Expr × List Item)
  | .word keyword :: .word name :: .punct 61 :: rest => do
    _root_.guard (keyword == letters "const" && fresh outer name)
    return (name, ← statement fuel rest)
  | _ => none

private def list : Scalar.Expr → Option (List Scalar.Expr)
  | .argsNil => some []
  | .argsCons head rest => (list rest).map (head :: ·)
  | _ => none

private def patch (start remove : Nat) (capture : Option Ident)
    (args : List Scalar.Expr) : Option Patch := do
  let items ← args.mapM (projection capture)
  if bound : start + remove ≤ maxLength then
    if enough : items.length ≤ remove then return ⟨start,remove,items,bound,enough⟩
  none

private def callPatch (array : Ident) (capture : Option Ident) (method : String)
    (e : Scalar.Expr) : Option Patch := do
  let .call (.field (.var receiver) key) args := e.ungroup | none
  _root_.guard (receiver == array && key == letters method)
  let .natural _ start :: .natural _ remove :: items ← list args | none
  patch start remove capture items

private def implementation (fuel : Nat) (xs : Ident) (capture : Option Ident)
    (ts : List Item) : Option (Option Ident × Patch) := do
  if ts.head?.any (Item.named "const") then
    let (target, e, rest) ← declaration fuel (xs :: capture.toList) ts
    let .array (.argsCons (.spread (.var source)) .argsNil) := e.ungroup | none
    _root_.guard (source == xs)
    let (call, tail) ← statement fuel rest
    let .var result ← returned fuel tail | none
    _root_.guard (result == target)
    return (some target, ← callPatch target capture "splice" call)
  return (none, ← callPatch xs capture "toSpliced" (← returned fuel ts))

private def slice (xs : Ident) (first : Bool) : Scalar.Expr → Option Nat
  | .spread (.call (.field (.var receiver) key) args) => do
    _root_.guard (receiver == xs && key == letters "slice")
    if first then
      let [.natural _ 0, .natural _ n] ← list args | none
      return n
    let [.natural _ n] ← list args | none
    return n
  | _ => none

private def reference (xs : Ident) (capture : Option Ident) (e : Scalar.Expr) : Option Patch := do
  let .array args := e.ungroup | none
  let left :: rest ← list args | none
  let start ← slice xs true left
  let stop ← slice xs false (← rest.getLast?)
  _root_.guard (start ≤ stop)
  patch start (stop-start) capture rest.dropLast

private def lengthOf (array : Ident) : Scalar.Expr → Bool
  | .field (.var name) key => name == array && key == letters "length"
  | _ => false

private def specification (fuel : Nat) (xs result : Ident) (capture : Option Ident)
    (ts : List Item) : Option (Ident × Patch × Ident × Ident) := do
  let outer := xs :: result :: capture.toList
  let (expected, e, tail) ← declaration fuel outer ts
  let spec ← reference xs capture e
  let .binary .andOp len rows := (← returned fuel tail).ungroup | none
  let .binary .eq l r := len.ungroup | none
  _root_.guard (lengthOf result l.ungroup && lengthOf expected r.ungroup)
  let .call (.field (.var source) method) (.argsCons (.callback item index body) .argsNil) :=
    rows.ungroup | none
  _root_.guard (source == result && method == letters "every" &&
    fresh (expected :: outer) item && fresh (item :: expected :: outer) index)
  let .binary .eq (.var y) (.access (.var values) (.var i)) := body.ungroup | none
  _root_.guard (y == item && values == expected && i == index)
  return (expected,spec,item,index)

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
  let (target, edit) ← implementation text.length array capture main
  let (expected, spec, item, index) ← specification text.length postArray result postCapture post
  return ⟨name,array,capture,target,edit,postArray,postCapture,result,expected,spec,item,index⟩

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
    ProgramCorrect ts js ↔ f.edit.remove = f.spec.remove ∧
      (f.edit.start = f.spec.start ∨ f.edit.remove = 0) ∧
      ∀ c, f.edit.values c = f.spec.values c :=
  (readPair_iff.mp parsed).correct.trans f.characterize

theorem verify (parsed : readPair ts js = some f)
    (count : f.edit.remove = f.spec.remove)
    (start : f.edit.start = f.spec.start ∨ f.edit.remove = 0)
    (same : ∀ c, f.edit.values c = f.spec.values c) :
    ProgramCorrect ts js := (characterize parsed).mpr ⟨count,start,same⟩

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
  have good := (f.test_iff c).mpr eq
  obtain ⟨checked, typed⟩ := f.checks c legal (f.edit.valid legal c)
  rw [good] at checked typed
  exact ⟨_, f.edit.typed_executes xs c, f.returns c legal, typed, checked⟩

theorem Corresponds.execution (pair : Corresponds ts js f) (xs : List Int)
    (legal : xs.length < NativeArray.limit) (c : Int) :
    (readTS ts).map (fun source => (source.typed xs c).execute.toOption) =
    (readJS js).map (fun target => target.output xs c) := by
  rw [pair.1, pair.2, Option.map_some, Option.map_some, f.returns c legal, File.typed, Patch.typed_executes]
  rfl

end ECMA.Arrays.Sparse.Splice
