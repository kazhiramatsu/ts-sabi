import ObjectEnumSyntax

/- Read a module-private enum and one exported unary bigint function.
   Only constant selectors and comparisons inspect the table, including
   computed reverse names. The selected affine branch can use BigInt
   conversions of the enum's numeric members. -/
namespace ECMA.Objects.Enums
open Source

namespace Reader
open Locals.Reader (entry)

private def member (owner : Ident) (e : Scalar.Expr) : Option Units := do
  let .field (.var base) key := e.ungroup | none
  _root_.guard (base == owner && memberName key)
  return units key

private def selector (owner : Ident) (e : Scalar.Expr) : Option Selector := do
  if let some name := member owner e then return .member name
  return .literal (← literal e.ungroup)

private def lookupKey (owner : Ident) (e : Scalar.Expr) : Option Selector := do
  if let some name := member owner e then return .literal (.text name)
  let .access (.var id) key := e.ungroup | none
  _root_.guard (id == owner)
  selector owner key

private def test (owner : Ident) : Scalar.Expr → Option Test
  | .grouped e => test owner e
  | .not e => do
    let t ← test owner e
    return {t with positive := !t.positive}
  | .binary op l r => do
    _root_.guard (op == .eq || op == .ne)
    return ⟨← lookupKey owner l, some (← literal r.ungroup), op == .eq⟩
  | .call (.field (.var obj) own) (.argsCons (.var target) (.argsCons key .argsNil)) => do
    _root_.guard (obj == letters "Object" && own == letters "hasOwn" && target == owner)
    return ⟨← selector owner key, none, true⟩
  | _ => none

private def tests (owner : Ident) : Scalar.Expr → Option (List Test)
  | .grouped e => tests owner e
  | .binary .andOp a b => do return (← tests owner a) ++ (← tests owner b)
  | e => do return [← test owner e]

private def output (owner input : Ident) : Scalar.Expr → Option Output
  | .grouped e => output owner input e
  | .var name => if name == input then some .input else none
  | .big n => some (.lit n)
  | .neg e => do
    match ← output owner input e with
    | .lit n => some (.lit (-n))
    | y => some (.scale (-1) y)
  | .call (.var id) (.argsCons e .argsNil) => do
    _root_.guard (id == letters "BigInt")
    return .member (← member owner e)
  | .binary op l r => do
    match op, ← output owner input l, ← output owner input r with
    | .add, a, b => some (.add a b)
    | .sub, a, b => some (.sub a b)
    | .mul, .lit k, b => some (.scale k b)
    | .mul, a, .lit k => some (.scale k a)
    | _, _, _ => none
  | _ => none

private def program (owner input : Ident) (members : List Member) (e : Scalar.Expr) :
    Option Program := do
  if let .branch cond l r := e.ungroup then
    return ⟨members, ← tests owner cond, ← output owner input l, ← output owner input r⟩
  let out ← output owner input e
  return ⟨members, [], out, out⟩

private def parse (typed : Bool) (text : List Nat) : Option File := do
  let fuel := text.length
  let raw ← items text
  let (owner, members, tail) ← if typed then typedEnum fuel raw else emittedEnum fuel raw
  let f ← entry typed fuel tail
  let some input := f.input | none
  _root_.guard (owner != f.name ++ letters "_ensures" && owner != input &&
    input != letters "BigInt" && f.name != letters "BigInt")
  let .word ret :: terms := f.code | none
  _root_.guard (ret == letters "return")
  let (e, [.punct 59]) ← Scalar.parse fuel 1 terms | none
  return ⟨owner, f.name, input, ← program owner input members e, f.post⟩

def read (typed : Bool) (text : List Nat) : Option File := do
  let f ← parse typed text
  if f.supported && f.enumName != f.name then some f else none

theorem admitted {typed : Bool} {text : List Nat} {f : File} (ok : read typed text = some f) :
    f.supported = true ∧ f.enumName ≠ f.name := by
  obtain ⟨g, _, eq⟩ := Option.bind_eq_some_iff.mp ok
  split at eq
  · rename_i good
    cases eq
    simpa using good
  · contradiction

end Reader

def readTS := Reader.read true
def readJS := Reader.read false

def Corresponds (ts js : List Nat) (f : File) :=
  readTS ts = some f ∧ readJS js = some f

def readPair (ts js : List Nat) : Option File := do
  let f ← readTS ts
  let g ← readJS js
  if f = g then some f else none

def check (ts js : List Nat) := (readPair ts js).any File.verify

def runFile (reading : Option File) (name : Ident) (inputs : List Int) : Action (List Int) :=
  match reading with
  | some f => if name = f.name then f.run inputs else unsupported
  | none => unsupported

def Executed (ts js : List Nat) (f : File) (inputs : List Int) : Prop :=
  ∀ s, ∃ out, runFile (readTS ts) f.name inputs s = some out ∧
    runFile (readJS js) f.name inputs s = some out ∧
    out.result = .ok (inputs.map fun x => (f.observe x).result) ∧
    out.events = f.program.events ∧ Replay.replay (heap s []) out.events = some out.heap ∧
    out.heap holder = record f.program.table ∧
    ∀ r, 1 < r → out.heap r = s r

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ (∀ inputs, Executed ts js f inputs) ∧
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

theorem Corresponds.run_eq (pair : Corresponds ts js f) (name : Ident) (inputs : List Int) :
    runFile (readTS ts) name inputs = runFile (readJS js) name inputs := by
  rw [pair.1, pair.2]

theorem Corresponds.supported (pair : Corresponds ts js f) : f.supported = true :=
  (Reader.admitted pair.1).1

theorem Corresponds.private_enum (pair : Corresponds ts js f) (inputs : List Int) (s : Heap) :
    runFile (readTS ts) f.enumName inputs s = none ∧
      runFile (readJS js) f.enumName inputs s = none := by
  simp [runFile, pair.1, pair.2, (Reader.admitted pair.1).2, unsupported]

theorem Corresponds.executed (pair : Corresponds ts js f) (inputs : List Int) :
    Executed ts js f inputs := by
  intro s
  have run := File.executed pair.supported s inputs
  refine ⟨⟨heap s f.program.table, .ok (inputs.map fun x => (f.observe x).result), f.program.events⟩,
    ?_, ?_, rfl, rfl, f.program.replayed s, heap_at s _, fun _ h => heap_frame s _ h⟩ <;>
    simp [runFile, pair.1, pair.2, run]

theorem Corresponds.correct (pair : Corresponds ts js f) (verified : f.verify = true) :
    ProgramCorrect ts js :=
  ⟨f, pair, pair.executed, (f.verify_iff.mp verified).2⟩

def Counterexample (ts js : List Nat) (f : File) (o : Observation) : Prop :=
  ∀ s, ∃ out, runFile (readTS ts) f.name [o.input] s = some out ∧
    runFile (readJS js) f.name [o.input] s = some out ∧
    out.result = .ok [o.result] ∧ f.holds o = false

theorem Corresponds.exposes {o : Observation} (pair : Corresponds ts js f)
    (hit : f.counterexample = some o) : Counterexample ts js f o := by
  intro s
  obtain ⟨out, src, dst, got, _⟩ := pair.executed [o.input] s
  obtain ⟨eq, failed⟩ := File.counterexample_correct hit
  exact ⟨out, src, dst, got.trans (congrArg (fun v : Observation => Except.ok [v.result]) eq.symm), failed⟩

theorem Corresponds.refuted {o : Observation} (pair : Corresponds ts js f)
    (hit : f.counterexample = some o) : ¬ProgramCorrect ts js := by
  rintro ⟨g, other, _, all⟩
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
  · rintro ⟨file, pair, _, all⟩
    have yes := file.verify_iff.mpr ⟨pair.supported, all⟩
    simp [check, readPair_iff.mpr pair, yes]

end ECMA.Objects.Enums
