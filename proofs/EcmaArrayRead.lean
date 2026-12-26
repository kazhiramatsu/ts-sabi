import EcmaArrayDecision
import EffectRead
import SourceTemplate

/- Independently decode the strict TS input and the ESNext output.
   The array and optional numeric parameter are the only data in scope.
   The postcondition compares its result parameter by === with a second
   read expression, optionally selected by a guard. -/
namespace ECMA.Arrays
open Source

namespace Reader

private def binding (name : Ident) : Bool :=
  Effect.Reader.binding name && name != letters "Number"

private def tokens (text : List Nat) : Option (List Item) := do
  _root_.guard (text.all fun c => c < 128 && ![0, 35, 92, 96].contains c)
  let raw ← Template.lex text
  _root_.guard (raw.all fun
    | .word w => !numberHead w || w == [48] || w == [49]
    | _ => true)
  group [] [] raw

private def arrayParameter (typed : Bool) : List Item → Option Ident
  | .word name :: rest => do
    _root_.guard (binding name)
    if typed then
      let [.punct 58, .word ro, .word elem, .group 91 []] := rest | none
      _root_.guard (ro == letters "readonly" && elem == letters "bigint")
    else _root_.guard rest.isEmpty
    return name
  | _ => none

private def annotation (typed numeric : Bool) (items : List Item) : Option (List Item) := do
  if !typed then return items
  let .punct 58 :: .word ty :: rest := items | none
  if numeric then
    _root_.guard (ty == letters "number")
    return rest
  let .punct 124 :: .word undef :: rest := rest | none
  _root_.guard (ty == letters "bigint" && undef == letters "undefined")
  return rest

private def parameter (typed numeric : Bool) : List Item → Option Ident
  | .word name :: rest => do
    _root_.guard (binding name)
    let [] ← annotation typed numeric rest | none
    return name
  | _ => none

private def inputs (typed : Bool) (params : List (List Item)) : Option (Ident × Option Ident) := do
  let raw :: rest := params | none
  let array ← arrayParameter typed raw
  if rest.isEmpty then return (array, none)
  let [arg] := rest | none
  let i ← parameter typed true arg
  _root_.guard (i != array)
  return (array, some i)

private def lengthOf (array : Ident) : Scalar.Expr → Bool
  | .field (.var name) field => name == array && field == letters "length"
  | _ => false

private def argIs (index : Option Ident) : Scalar.Expr → Bool
  | .var name => some name == index
  | _ => false

private def zero : Scalar.Expr → Bool
  | .natural _ 0 => true
  | _ => false

private def integer (index : Option Ident) : Scalar.Expr → Bool
  | .call (.field (.var name) method) (.argsCons x .argsNil) =>
    name == letters "Number" && method == letters "isInteger" && argIs index x.ungroup
  | _ => false

private def nonnegative (index : Option Ident) : Scalar.Expr → Bool
  | .binary .ge x n | .binary .le n x => argIs index x.ungroup && zero n.ungroup
  | _ => false

private def inside (array : Ident) (index : Option Ident) (expr : Scalar.Expr) : Bool :=
  match expr with
  | .binary .andOp start finish =>
    match start.ungroup, finish.ungroup with
    | .binary .andOp a b, .binary .lt x n
    | .binary .andOp a b, .binary .gt n x =>
      integer index a.ungroup && nonnegative index b.ungroup && argIs index x.ungroup &&
        lengthOf array n.ungroup
    | _, _ => false
  | _ => false

private def test (array : Ident) (index : Option Ident) (e : Scalar.Expr) : Option Test := do
  if inside array index e.ungroup then return .inside
  let .binary op a b := e.ungroup | none
  let left := lengthOf array a.ungroup && zero b.ungroup
  let right := lengthOf array b.ungroup && zero a.ungroup
  _root_.guard (left || right)
  match op with
  | .eq => some .empty
  | .ne => some .nonempty
  | .gt => if left then some .nonempty else none
  | .lt => if right then some .nonempty else none
  | _ => none

private def position (array : Ident) (index : Option Ident) (relative : Bool) (e : Scalar.Expr) :
    Option Key := do
  if zero e.ungroup then return .first
  if argIs index e.ungroup then return .argument
  match e.ungroup with
  | .neg (.natural _ 1) => if relative then some .last else none
  | .binary .sub n (.natural _ 1) =>
    if !relative && lengthOf array n.ungroup then some .last else none
  | _ => none

private def query (array : Ident) (index : Option Ident) : Scalar.Expr → Option Query
  | .grouped x => query array index x
  | .var w => if w == letters "undefined" then some .absent else none
  | .field x key => if lengthOf array (.field x key) then some .length else none
  | .access (.var receiver) key => do
    _root_.guard (receiver == array)
    return .index (← position array index false key)
  | .call (.field (.var receiver) method) (.argsCons key .argsNil) => do
    _root_.guard (receiver == array && method == letters "at")
    return .relative (← position array index true key)
  | .branch t yes no => do
    return .branch (← test array index t) (← query array index yes) (← query array index no)
  | _ => none

private def contract (array : Ident) (index : Option Ident) (result : Ident) :
    Scalar.Expr → Option Query
  | .grouped x => contract array index result x
  | .binary .eq a b => do
    if argIs (some result) a.ungroup then return ← query array index b
    _root_.guard (argIs (some result) b.ungroup)
    query array index a
  | .branch t yes no => do
    return .branch (← test array index t) (← contract array index result yes)
      (← contract array index result no)
  | _ => none

private def numeric : Query → Option Bool
  | .length => some true
  | .branch _ yes no => do
    let useNumber ← numeric yes
    _root_.guard (useNumber == (← numeric no))
    return useNumber
  | _ => some false

private def returned (fuel : Nat) : List Item → Option (Scalar.Expr × List Item)
  | .word keyword :: tail => do
    _root_.guard (keyword == letters "return")
    let (expr, rest) ← Scalar.parse fuel 1 tail
    match rest with
    | [] => some (expr, [])
    | .punct 59 :: next => some (expr, next)
    | _ => none
  | _ => none

private def arm (fuel : Nat) : List Item → Option (Scalar.Expr × List Item)
  | .group 123 inner :: rest => do
    let (e, []) ← returned fuel inner | none
    return (e, rest)
  | raw => returned fuel raw

private def block (fuel : Nat) (body : List Item) : Option Scalar.Expr := do
  if let .word keyword :: .group 40 cond :: more := body then
    if keyword == letters "if" then
      let (t, []) ← Scalar.parse fuel 1 cond | none
      let (yes, tail) ← arm fuel more
      let rest := match tail with
        | .word w :: ts => if w == letters "else" then ts else tail
        | _ => tail
      let (no, []) ← arm fuel rest | none
      return .branch t yes no
  let (e, []) ← returned fuel body | none
  return e

def read (typed : Bool) (text : List Nat) : Option File := do
  let .word pub :: .word fn :: .word name :: .group 40 params :: rest ← tokens text | none
  _root_.guard (pub == letters "export" && fn == letters "function" &&
    binding name && !Effect.specName name)
  let (array, index) ← inputs typed (params.splitOnP (Item.atCode 44))
  let asNumber := typed && (rest[1]?).any (Item.named "number")
  let .group 123 main :: .word postFn :: .word postName :: .group 40 args :: tail ←
    annotation typed asNumber rest | none
  _root_.guard (postFn == letters "function" && postName == name ++ Effect.ensures)
  let body ← query array index (← block text.length main)
  let isNumber ← numeric body
  _root_.guard (!typed || asNumber == isNumber)
  let postArgs := args.splitOnP (Item.atCode 44)
  let (postArray, postIndex) ← inputs typed postArgs.dropLast
  _root_.guard (index.isSome == postIndex.isSome)
  let result ← parameter typed isNumber (← postArgs.getLast?)
  _root_.guard (postArray != result && postIndex != some result)
  let final ← if typed then do
      let .punct 58 :: .word b :: last := tail | none
      _root_.guard (b == letters "boolean")
      some last
    else some tail
  let [.group 123 post] := final | none
  let spec ← contract postArray postIndex result (← block text.length post)
  _root_.guard ((← numeric spec) == isNumber)
  return ⟨name, array, index, postArray, postIndex, result, body, spec⟩

end Reader

def readTS := Reader.read true
def readJS := Reader.read false

def Corresponds (ts js : List Nat) (f : File) : Prop :=
  readTS ts = some f ∧ readJS js = some f

def readPair (ts js : List Nat) : Option File := do
  let f ← readTS ts
  let g ← readJS js
  if f = g then some f else none

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ f.Correct

variable {ts js : List Nat} {f : File} {w : Witness}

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
    ProgramCorrect ts js ↔ f.certified = true := by
  rw [File.certified_iff]
  constructor
  · rintro ⟨g, other, proof⟩
    obtain rfl : g = f := Option.some.inj (other.1.symm.trans pair.1)
    exact proof
  · exact fun proof => ⟨f, pair, proof⟩

theorem verify (parsed : readPair ts js = some f) (ok : f.certified = true) :
    ProgramCorrect ts js :=
  (readPair_iff.mp parsed).correct.mpr ok

theorem failed_at (parsed : readPair ts js = some f) (chosen : f.witness = some w) :
    ¬ ProgramCorrect ts js := by
  intro valid
  exact File.refuted chosen (File.sound ((readPair_iff.mp parsed).correct.mp valid))

theorem program_iff :
    (readPair ts js).any File.certified = true ↔ ProgramCorrect ts js := by
  cases parsed : readPair ts js with
  | some f => exact (readPair_iff.mp parsed).correct.symm
  | none =>
    refine iff_of_false (by simp) ?_
    rintro ⟨f, pair, _⟩
    have ok := readPair_iff.mpr pair
    rw [parsed] at ok
    contradiction

theorem counterexample (chosen : (readPair ts js).bind File.witness = some w) :
    ¬ ProgramCorrect ts js ∧ ∃ file, Corresponds ts js file ∧ file.Counterexample w := by
  obtain ⟨file, parsed, hit⟩ := Option.bind_eq_some_iff.mp chosen
  exact ⟨failed_at parsed hit, file, readPair_iff.mp parsed, File.witness_sound hit⟩

end ECMA.Arrays
