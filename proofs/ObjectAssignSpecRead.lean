import ObjectAssignSpec
import ObjectPostRead

/- A Cell postcondition may compare identities, equate post-call
   fields, form positive conjunctions and disjunctions, and branch on
   identity. A field inequality cannot be inferred from two distinct
   labels, so it is deliberately outside the language. -/
namespace ECMA.Objects.Assign.Spec
open Source

namespace Reader

private structure Names where
  target : Ident
  first : Ident
  third : Option Ident

private def Names.role (names : Names) (n : Ident) : Option Role := do
  if n == names.target then return .dst
  if n == names.first then return .src
  if some n == names.third then return .other
  if n == letters "result" then return .result
  none

private def Names.operand (names : Names) : Input → Option Operand
  | .null => some .null
  | .undef => some .undef
  | .param name => do return .param (← names.role name)

private def variableRole (names : Names) (term : Scalar.Expr) : Option Role := do
  let .var id := term.ungroup | none
  names.role id

private def field (names : Names) (term : Scalar.Expr) : Option Field := do
  let .field obj key := term.ungroup | none
  let role ← variableRole names obj
  if key == letters "x" then return ⟨role, .x⟩
  if key == letters "y" then return ⟨role, .y⟩
  none

private def identity (names : Names) (expr : Scalar.Expr) : Option Identity := do
  let .binary op l r := expr.ungroup | none
  _root_.guard (op == .eq || op == .ne)
  return ⟨← variableRole names l, ← variableRole names r, op == .eq⟩

private def formula (names : Names) : Scalar.Expr → Option Predicate
  | .grouped e => formula names e
  | .binary .andOp l r => do return .both (← formula names l) (← formula names r)
  | .binary .orOp l r => do return .either (← formula names l) (← formula names r)
  | .branch g y n => do
    return .branch (← identity names g) (← formula names y) (← formula names n)
  | .binary op l r => do
    if let some test := identity names (.binary op l r) then return .identity test
    _root_.guard (op == .eq)
    return .fields (← field names l) (← field names r)
  | _ => none

private def signature (typed : Bool) : List Ident → List (List Item) → Bool
  | [], [result] => Post.parameter typed (letters "result") "Cell" result
  | name :: names, arg :: args =>
    name != letters "result" && Post.parameter typed name "Cell" arg && signature typed names args
  | _, _ => false

private theorem separate {names : Names}
    (ok : names.third.all (fun n => n != names.target && n != names.first) = true) :
    ∀ n, names.third = some n → n ≠ names.target ∧ n ≠ names.first := by
  intro n present
  simpa [present] using ok

def read (typed : Bool) (text : List Nat) : Option File := do
  let (original, suffix) ← Post.split typed text
  let program ← Assign.Reader.read typed original
  let target :: first :: remaining := program.parameters | none
  let third ← match remaining with
    | [] => some none
    | [other] => some (some other)
    | _ => none
  let names := {target, first, third : Names}
  let sources ← program.sources.mapM names.operand
  let (args, expr) ← Post.read typed program.name suffix
  _root_.guard (signature typed program.parameters args)
  let post ← formula names expr
  if d : first ≠ target then
    if h : names.third.all (fun n => n != names.target && n != names.first) then
      let f : File := ⟨program.name, target, first, third, sources, post, d, separate h⟩
      _root_.guard (f.program == program)
      return f
  none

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

def runFile (reading : Option File) (name : Ident) (m : Methods) (env : Env) : Action Val :=
  Assign.runFile (reading.map File.program) name m env

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ env shape initial s, Admitted f env shape initial s → ∀ h,
    let out := f.program.outcome env shape initial s
    let obs := f.observe (f.args env) initial
    runFile (readTS ts) f.name (ordinary h 1) env s = some out ∧
    runFile (readJS js) f.name (ordinary h 1) env s = some out ∧
    extract f env s out = some obs ∧
    (∀ i, readValues (out.heap (env (f.ident i))) = some (obs.values i)) ∧ f.holds obs = true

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

theorem Corresponds.run_eq (pair : Corresponds ts js f) (name : Ident) (m : Methods) (env : Env) :
    runFile (readTS ts) name m env = runFile (readJS js) name m env := by
  rw [pair.1, pair.2]

theorem Corresponds.executed (matched : Corresponds ts js f) {s : Heap} {env : Env}
    {shape : Ref → Layout} {initial : Ref → Values} (ok : Admitted f env shape initial s)
    (h : Hooks) :
    let out := f.program.outcome env shape initial s
    runFile (readTS ts) f.name (ordinary h 1) env s = some out ∧
    runFile (readJS js) f.name (ordinary h 1) env s = some out ∧
    extract f env s out = some (f.observe (f.args env) initial) := by
  have eq : f.program.name = f.name := rfl
  simp [runFile, Assign.runFile, matched.1, matched.2, eq,
    Assign.File.correct h ok.operation, File.extracted ok]

theorem Corresponds.correct (matched : Corresponds ts js f) (ok : f.verify = true) :
    ProgramCorrect ts js := by
  refine ⟨f, matched, fun env shape initial s yes h => ?_⟩
  obtain ⟨source, target, actual⟩ := matched.executed yes h
  exact ⟨source, target, actual, File.fields yes, f.verify_iff.mp ok env initial⟩

private def noHooks : Hooks := fun _ _ _ => unsupported

def Counterexample (ts js : List Nat) (f : File) (o : Observation) : Prop :=
  let env := f.env o.args
  let out := f.program.outcome env witnessShape tags heap
  runFile (readTS ts) f.name (ordinary noHooks 1) env heap = some out ∧
  runFile (readJS js) f.name (ordinary noHooks 1) env heap = some out ∧
  extract f env heap out = some o ∧ f.holds o = false

theorem Corresponds.exposes {o : Observation} (matched : Corresponds ts js f)
    (hit : f.counterexample = some o) : Counterexample ts js f o := by
  obtain ⟨source, target, actual⟩ := matched.executed (admitted f (f.env o.args)) noHooks
  obtain ⟨eq, failed⟩ := File.counterexample_correct hit
  exact ⟨source, target, actual.trans (congrArg some eq.symm), failed⟩

theorem Corresponds.refuted {o : Observation} (matched : Corresponds ts js f)
    (hit : f.counterexample = some o) : ¬ProgramCorrect ts js := by
  rintro ⟨g, other, all⟩
  obtain rfl := Option.some.inj (matched.1.symm.trans other.1)
  have ok := (all _ _ _ _ (admitted f (f.env o.args)) noHooks).2.2.2.2
  obtain ⟨eq, bad⟩ := File.counterexample_correct hit
  rw [← eq, bad] at ok
  contradiction

theorem program_iff : check ts js = true ↔ ProgramCorrect ts js := by
  constructor
  · intro ok
    obtain ⟨file, found, yes⟩ := (Option.any_eq_true ..).mp ok
    exact (readPair_iff.mp found).correct yes
  · rintro ⟨file, pair, correct⟩
    have verified := file.verify_iff.mpr fun env initial => by
      let s : Heap := fun i => (witnessShape i).cell (initial i)
      have ok : Admitted file env witnessShape initial s := fun _ => rfl
      exact (correct _ _ _ _ ok noHooks).2.2.2.2
    simp [check, readPair_iff.mpr pair, verified]

end ECMA.Objects.Assign.Spec
