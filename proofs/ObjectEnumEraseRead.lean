import ObjectEnumErase

/- The TypeScript reader requires a const enum and parses references.
   The JavaScript reader accepts only literal replacements, with no
   enum declaration, IIFE, member lookup or original type annotation. -/
namespace ECMA.Objects.Enums.Erased
open Source

namespace Reader
open Enums.Reader (items units literal memberName typedEnum)
open Locals.Reader (entry)

-- Only direct member names or constant string keys are allowed. In
-- particular E[E.First], E[0], and access to the enum object all fail.
def reference (owner : Ident) (e : Scalar.Expr) : Option Units := do
  let (base, name) ← match e.ungroup with
    | .field (.var base) name => some (base, name)
    | .access (.var base) (.str key) => some (base, key.map UInt16.toNat)
    | _ => none
  _root_.guard (base == owner && memberName name)
  return units name

theorem no_reverse (owner a b key : Ident) :
    reference owner (.access (.var a) (.field (.var b) key)) = none := rfl

theorem no_numeric (owner a : Ident) (rank n : Nat) :
    reference owner (.access (.var a) (.natural rank n)) = none := rfl

private def numeric (e : Scalar.Expr) : Option Integer := do
  let .number i ← literal e.ungroup | none
  return i

private def comparisons (read : Scalar.Expr → Option α) : Scalar.Expr → Option (List (Test α))
  | .grouped e => comparisons read e
  | .binary .andOp a b => do return (← comparisons read a) ++ (← comparisons read b)
  | .binary op l r => do
    _root_.guard (op == .eq || op == .ne)
    return [⟨← read l.ungroup, ← literal r.ungroup, op == .eq⟩]
  | _ => none

private def multiplier : Term α → Option Int
  | .big n => some n
  | .neg (.big n) => some (- (Int.ofNat n))
  | _ => none

private def term (read : Scalar.Expr → Option α) (input : Ident) :
    Scalar.Expr → Option (Term α)
  | .grouped e => term read input e
  | .var id => if id == input then some .input else none
  | .big n => some (.big n)
  | .neg e => do return .neg (← term read input e)
  | .call (.var id) (.argsCons e .argsNil) => do
    _root_.guard (id == letters "BigInt")
    return .convert (← read e)
  | .binary op l r => do
    let a ← term read input l
    let b ← term read input r
    match op with
    | .add => some (.add a b)
    | .sub => some (.sub a b)
    | .mul =>
      if let some k := multiplier a then return .scale true k b
      return .scale false (← multiplier b) a
    | _ => none
  | _ => none

private def program (read : Scalar.Expr → Option α) (argument : Scalar.Expr → Option β)
    (input : Ident) (e : Scalar.Expr) : Option (Program α β) := do
  if let .branch cond l r := e.ungroup then
    return ⟨← comparisons read cond, ← term argument input l, ← term argument input r⟩
  let out ← term argument input e
  _root_.guard (!out.occurrences.isEmpty)
  return ⟨[], out, .input⟩

private def signature (typed : Bool) (fuel : Nat) (body : List Item) :
    Option (Ident × Ident × List Locals.Clause × Scalar.Expr) := do
  let f ← entry typed fuel body
  let some input := f.input | none
  _root_.guard (input != letters "BigInt" && f.name != letters "BigInt")
  let .word ret :: terms := f.code | none
  _root_.guard (ret == letters "return")
  let (e, [.punct 59]) ← Scalar.parse fuel 1 terms | none
  return (f.name, input, f.post, e)

def source (text : List Nat) : Option Typed := do
  let fuel := text.length
  let .word kw :: raw ← items text | none
  _root_.guard (kw == letters "const")
  let (owner, members, rest) ← typedEnum fuel raw
  let (name, input, post, e) ← signature true fuel rest
  _root_.guard (owner != name && owner != name ++ letters "_ensures" && owner != input)
  let body ← program (reference owner) (reference owner) input e
  return ⟨owner, members, name, input, body, post⟩

def emitted (text : List Nat) : Option File := do
  let (name, input, post, e) ← signature false text.length (← items text)
  return ⟨name, input, ← program literal numeric input e, post⟩

end Reader

def readTS (ts : List Nat) : Option File := (Reader.source ts).bind Typed.erase
def readJS := Reader.emitted

def Corresponds (ts js : List Nat) (f : File) :=
  readTS ts = some f ∧ readJS js = some f

def readPair (ts js : List Nat) : Option File := do
  let f ← readTS ts
  let g ← readJS js
  if f = g then some f else none

def check (ts js : List Nat) := (readPair ts js).any File.verify

def runTS (ts : List Nat) (name : Ident) (inputs : List Int) : Action (List Int) :=
  match Reader.source ts with
  | some src => if name = src.name then src.run inputs else unsupported
  | none => unsupported

def runJS (js : List Nat) (name : Ident) (inputs : List Int) : Action (List Int) :=
  match readJS js with
  | some f => if name = f.name then f.run inputs else unsupported
  | none => unsupported

def Replaced (ts : List Nat) (f : File) : Prop :=
  ∃ src, Reader.source ts = some src ∧ src.erase = some f ∧
    Substituted src.bindings src.program f.program

def Executed (ts js : List Nat) (f : File) (inputs : List Int) : Prop :=
  ∀ s, let out : Finish (List Int) := ⟨s, .ok (inputs.map fun x => (f.observe x).result), []⟩
    runTS ts f.name inputs s = some out ∧ runJS js f.name inputs s = some out

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ Replaced ts f ∧ (∀ inputs, Executed ts js f inputs) ∧
    ∀ x, f.holds (f.observe x) = true

variable {ts js : List Nat} {f : File}

theorem readPair_iff : readPair ts js = some f ↔ Corresponds ts js f := by
  constructor
  · intro accepted
    obtain ⟨a, source, rest⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨b, emission, checked⟩ := Option.bind_eq_some_iff.mp rest
    split at checked
    · cases checked
      subst b
      exact ⟨source, emission⟩
    contradiction
  · intro pair
    simp [readPair, pair.1, pair.2]

theorem Corresponds.replaced (pair : Corresponds ts js f) : Replaced ts f := by
  obtain ⟨src, found, erased⟩ := Option.bind_eq_some_iff.mp pair.1
  exact ⟨src, found, erased, Typed.substituted erased⟩

theorem Corresponds.run_eq (pair : Corresponds ts js f) (name : Ident) (inputs : List Int) :
    runTS ts name inputs = runJS js name inputs := by
  obtain ⟨src, found, erased, _⟩ := pair.replaced
  simp [runTS, runJS, found, pair.2, (Typed.aligned erased).1, Typed.run_eq erased]

theorem Corresponds.executed (pair : Corresponds ts js f) (inputs : List Int) :
    Executed ts js f inputs := by
  intro s
  rw [pair.run_eq]
  simp [runJS, pair.2, f.executed]

theorem Corresponds.correct (pair : Corresponds ts js f) (verified : f.verify = true) :
    ProgramCorrect ts js :=
  ⟨f, pair, pair.replaced, pair.executed, f.verify_iff.mp verified⟩

def Counterexample (ts js : List Nat) (f : File) (o : Observation) : Prop :=
  ∀ s, runTS ts f.name [o.input] s = some ⟨s, .ok [o.result], []⟩ ∧
    runJS js f.name [o.input] s = some ⟨s, .ok [o.result], []⟩ ∧ f.holds o = false

theorem Corresponds.exposes {o : Observation} (pair : Corresponds ts js f)
    (hit : f.counterexample = some o) : Counterexample ts js f o := by
  intro s
  obtain ⟨source, emitted⟩ := pair.executed [o.input] s
  obtain ⟨eq, failed⟩ := File.counterexample_correct hit
  have same : (f.observe o.input).result = o.result := congrArg Locals.Observation.result eq.symm
  simp only [List.map_cons, List.map_nil, same] at source emitted
  exact ⟨source, emitted, failed⟩

theorem Corresponds.refuted {o : Observation} (pair : Corresponds ts js f)
    (hit : f.counterexample = some o) : ¬ProgramCorrect ts js := by
  rintro ⟨g, other, _, _, all⟩
  obtain rfl := Option.some.inj (pair.1.symm.trans other.1)
  have yes := all o.input
  obtain ⟨eq, failed⟩ := File.counterexample_correct hit
  rw [← eq, failed] at yes
  contradiction

theorem program_iff : check ts js = true ↔ ProgramCorrect ts js := by
  constructor
  · intro ok
    obtain ⟨file, found, yes⟩ := (Option.any_eq_true ..).mp ok
    exact (readPair_iff.mp found).correct yes
  · rintro ⟨file, pair, _, _, all⟩
    have yes := file.verify_iff.mpr all
    simp [check, readPair_iff.mpr pair, yes]

end ECMA.Objects.Enums.Erased
