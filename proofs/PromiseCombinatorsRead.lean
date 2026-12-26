import PromiseCombinatorsRun
import AsyncRead

/- One closed module returns an intrinsic Promise combinator directly.
   The array is a dense literal of pure bigint expressions, native
   Promise.resolve or Promise.reject calls, or conditional choices among
   them. Every argument is independently read from each text. No holes,
   spreads, accessors, imported bindings or shadowing of Promise. -/
namespace ECMA.Promises.Combinators.Source
open _root_.Source
open AsyncFunctions (Arithmetic Condition)

inductive Element where
  | plain (v : Arithmetic)
  | resolve (v : Arithmetic)
  | reject (e : Arithmetic)
  | branch (test : Condition) (yes no : Element)
  deriving DecidableEq

def Element.eval (env : Effect.Store) : Element → Input
  | .plain v => .plain (v.eval env)
  | .resolve v => .resolve (v.eval env)
  | .reject e => .reject (e.eval env)
  | .branch c yes no => if c.eval env then yes.eval env else no.eval env

structure File where
  name : Ident
  param : Ident
  kind : Kind
  elements : List Element
  deriving DecidableEq

def File.inputs (f : File) (x : Int) : List Input :=
  f.elements.map (Element.eval (Effect.put (fun _ => 0) f.param x))

namespace Reader

private def kind (method : Ident) : Option Kind := do
  if method == letters "all" then return .all
  if method == letters "allSettled" then return .allSettled
  if method == letters "any" then return .any
  if method == letters "race" then return .race
  none

private def annotation (typed : Bool) (method : Kind) (items : List Item) : Bool :=
  if !typed then items.isEmpty else
  match items, method with
  | [.punct 58,.word p,.punct 60,.word b,.group 91 [],.punct 62], .all =>
    p == letters "Promise" && b == letters "bigint"
  | [.punct 58,.word p,.punct 60,.word r,.punct 60,.word b,.punct 62,.group 91 [],.punct 62],
      .allSettled =>
    p == letters "Promise" && r == letters "PromiseSettledResult" && b == letters "bigint"
  | [.punct 58,.word p,.punct 60,.word b,.punct 62], .any
  | [.punct 58,.word p,.punct 60,.word b,.punct 62], .race =>
    p == letters "Promise" && b == letters "bigint"
  | _, _ => false

private def arithmetic (param : Ident) (fuel : Nat) (items : List Item) :
    Option Arithmetic := do
  let (e, []) ← Scalar.parse fuel 1 items | none
  AsyncFunctions.Reader.arithmetic [param] e

private def atom (typed : Bool) (param : Ident) (fuel : Nat) (items : List Item) :
    Option Element := do
  if let .word cls :: .punct 46 :: .word method :: rest := items then
    _root_.guard (cls == letters "Promise")
    let arg ← match rest with
      | [.group 40 arg] => some arg
      | [.punct 60,.word b,.punct 62,.group 40 arg] => do
        _root_.guard (typed && b == letters "bigint")
        some arg
      | _ => none
    let v ← arithmetic param fuel arg
    if method == letters "resolve" then return .resolve v
    if method == letters "reject" then return .reject v
    none
  else return .plain (← arithmetic param fuel items)

private def element (typed : Bool) (param : Ident) (fuel : Nat) (items : List Item) :
    Option Element := do
  if let [test,arms] := items.splitOnP (Item.atCode 63) then
    let (e, []) ← Scalar.parse fuel 1 test | none
    let cond ← AsyncFunctions.Reader.condition [param] e
    let [yes,no] := arms.splitOnP (Item.atCode 58) | none
    return .branch cond (← atom typed param fuel yes) (← atom typed param fuel no)
  atom typed param fuel items

private def decode (typed : Bool) (text : List Nat) : Option File := do
  _root_.guard (text.all fun c => c < 128 && ![34,35,39,47,92,96].contains c)
  _root_.guard (AsyncFunctions.Reader.contiguous text &&
    (text.splitOnP lineEnd).all AsyncFunctions.Reader.safeLine)
  let tokens ← lex text
  _root_.guard (tokens.all AsyncFunctions.Reader.clean)
  let .word pub :: .word fn :: .word name :: .group 40 params :: tail ← group [] [] tokens | none
  _root_.guard (pub == letters "export" && fn == letters "function" &&
    Effect.Reader.binding name && !Effect.specName name && name != letters "Promise")
  let param ← AsyncFunctions.Reader.parameter typed params
  _root_.guard (param != letters "Promise")
  let some (.group 123 [.word ret,.word cls,.punct 46,.word method,.group 40 [.group 91 raw],
    .punct 59]) := tail.getLast? | none
  _root_.guard (ret == letters "return" && cls == letters "Promise")
  let k ← kind method
  _root_.guard (annotation typed k tail.dropLast)
  let parts := if raw.isEmpty then [] else raw.splitOnP (Item.atCode 44)
  let elements ← parts.mapM (element typed param text.length)
  return ⟨name,param,k,elements⟩

def read (typed : Bool) (text : List Nat) : Option File := do
  let f ← decode typed text
  if f.elements.length ≤ 4294967295 then some f else none

theorem bounded {typed : Bool} {text : List Nat} {f : File} (parsed : read typed text = some f) :
    f.elements.length ≤ 4294967295 := by
  obtain ⟨_,_,accepted⟩ := Option.bind_eq_some_iff.mp parsed
  split at accepted
  · cases accepted; assumption
  · contradiction

end Reader

def readTS := Reader.read true
def readJS := Reader.read false

def Corresponds (ts js : List Nat) (f : File) := readTS ts = some f ∧ readJS js = some f

def readPair (ts js : List Nat) : Option File := do
  let f ← readTS ts
  let g ← readJS js
  if f = g then some f else none

def runFile (reading : Option File) (name : Ident) (x : Int) : Option Session := do
  let f ← reading
  _root_.guard (name == f.name)
  execute f.kind (f.inputs x)

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ x : Int, ∃ t,
    runFile (readTS ts) f.name x = some t ∧ runFile (readJS js) f.name x = some t ∧
    Specification f.kind (f.inputs x) t ∧
    (t.state.promises (arena f.elements.length).target = some (.pending []) ↔
      f.kind = .race ∧ f.elements = [])

variable {ts js : List Nat} {f : File}

theorem readPair_iff : readPair ts js = some f ↔ Corresponds ts js f := by
  constructor
  · intro accepted
    obtain ⟨a, source, rest⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨b, target, rest⟩ := Option.bind_eq_some_iff.mp rest
    split at rest
    · subst b
      cases rest
      exact ⟨source, target⟩
    · contradiction
  · intro pair
    simp [readPair, pair.1, pair.2]

theorem Corresponds.run_eq (pair : Corresponds ts js f) (name : Ident) (x : Int) :
    runFile (readTS ts) name x = runFile (readJS js) name x := by rw [pair.1, pair.2]

theorem Specification.pending_iff {kind : Kind} {items : List Input} {t : Session}
    (spec : Specification kind items t) :
    t.state.promises (arena items.length).target = some (.pending []) ↔ kind = .race ∧ items = [] := by
  rw [← no_winner]
  have out := spec.outcome
  cases h : expected kind items with
  | none =>
    rw [h] at out
    exact ⟨fun _ => rfl, fun _ => out.1⟩
  | some answer =>
    rw [h] at out
    obtain ⟨_,published⟩ := out
    rw [published.settled]
    cases answer.outcome (arena items.length) <;> simp [Status.settled]

theorem Corresponds.correct (pair : Corresponds ts js f) : ProgramCorrect ts js := by
  refine ⟨f,pair,?_⟩
  intro x
  have size : (f.inputs x).length ≤ 4294967295 := by
    simpa [File.inputs] using Reader.bounded pair.1
  obtain ⟨t,ran,spec⟩ := total f.kind (f.inputs x) size
  refine ⟨t,by simp [runFile,pair.1,_root_.guard,ran],by simp [runFile,pair.2,_root_.guard,ran],
    spec,?_⟩
  simpa [File.inputs] using spec.pending_iff

theorem verify (parsed : readPair ts js = some f) : ProgramCorrect ts js :=
  (readPair_iff.mp parsed).correct

theorem program_iff : (readPair ts js).isSome = true ↔ ProgramCorrect ts js := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨_,parsed⟩
    exact verify parsed
  · rintro ⟨f,pair,_⟩
    exact ⟨f, readPair_iff.mpr pair⟩

end ECMA.Promises.Combinators.Source
