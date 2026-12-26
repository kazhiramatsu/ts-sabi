import EcmaArrayRangeFile
import AsyncRead
import EffectRead
import SourceTemplate

/- Read chains of reverse, toReversed, copyWithin and fill independently
   from a typed module and the emitted module. The source is copied
   before any mutation. Positions are signed decimal integer literals.
   Fill values may use arithmetic on an optional bigint capture. -/
namespace ECMA.Arrays.Sparse.RangeOps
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

private def position (e : Scalar.Expr) : Option Index := do
  let z ← match e.ungroup with
    | .natural _ n => some (Int.ofNat n)
    | .neg (.natural _ n) => some (-(Int.ofNat n))
    | _ => none
  if h : z.natAbs ≤ maxLength then return ⟨z,h⟩
  none

private def operation (capture : Option Ident) (name : Ident) (parts : List Scalar.Expr) :
    Option Step := do
  if name == letters "reverse" then
    _root_.guard parts.isEmpty
    return .reverse
  if name == letters "toReversed" then
    _root_.guard parts.isEmpty
    return .toReversed
  if name == letters "copyWithin" then
    match parts with
    | [target,start] => return .copyWithin (← position target) (← position start) none
    | [target,start,stop] => return .copyWithin (← position target) (← position start) (some (← position stop))
    | _ => none
  else if name == letters "fill" then
    match parts with
    | [v] => return .fill (← projection capture v) ⟨0,by decide⟩ none
    | [v,start] => return .fill (← projection capture v) (← position start) none
    | [v,start,stop] => return .fill (← projection capture v) (← position start) (some (← position stop))
    | _ => none
  else none

private def pipeline (xs : Ident) (capture : Option Ident) : Scalar.Expr → List Step → Option Body
  | .grouped inner, rest => pipeline xs capture inner rest
  | .array (.argsCons (.spread (.var name)) .argsNil), rest => do
    _root_.guard (name == xs)
    return .spread rest
  | .var name, .toReversed :: rest => do
    _root_.guard (name == xs)
    return .reversed rest
  | .call (.field recv name) values, rest => do
    let step ← operation capture name (← list values)
    pipeline xs capture recv (step :: rest)
  | _, _ => none

private def lengthOf (array : Ident) : Scalar.Expr → Bool
  | .field (.var name) key => name == array && key == letters "length"
  | _ => false

private def specification (fuel : Nat) (xs result : Ident) (capture : Option Ident)
    (ts : List Item) : Option (Ident × Body × Ident × Ident) := do
  let outer := xs :: result :: capture.toList
  let (expected, e, tail) ← declaration fuel outer ts
  let spec ← pipeline xs capture e []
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
  let edit ← pipeline array capture (← returned text.length main) []
  let (expected, spec, item, index) ← specification text.length postArray result postCapture post
  return ⟨name,array,capture,edit,postArray,postCapture,result,expected,spec,item,index⟩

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
    ProgramCorrect ts js ↔ ∀ (c : Int) (n i : Nat), n < NativeArray.limit → i < n →
      f.pick c n i = f.expect c n i :=
  (readPair_iff.mp parsed).correct.trans f.characterize

theorem verify (parsed : readPair ts js = some f)
    (same : ∀ (c : Int) (n i : Nat), n < NativeArray.limit → i < n →
      f.pick c n i = f.expect c n i) :
    ProgramCorrect ts js := (characterize parsed).mpr same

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
  obtain ⟨checked, typed⟩ := f.checks c legal (legal_steps f.edit.steps c legal)
  rw [good] at checked typed
  exact ⟨_, Term.execute_ret _, f.returns c legal, typed, checked⟩

theorem Corresponds.execution (pair : Corresponds ts js f) (xs : List Int)
    (legal : xs.length < NativeArray.limit) (c : Int) :
    (readTS ts).map (fun source => (source.typed xs c).execute.toOption) =
    (readJS js).map (fun target => target.output xs c) := by
  rw [pair.1, pair.2, Option.map_some, Option.map_some, f.returns c legal, File.typed, Term.execute_ret]
  rfl

end ECMA.Arrays.Sparse.RangeOps
