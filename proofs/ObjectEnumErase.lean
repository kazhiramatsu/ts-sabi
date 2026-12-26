import ObjectEnumSyntax

/- A const enum has no runtime object. The typed program carries
   references to members. Each reference must become the corresponding
   literal at that position in the emitted program, even in a branch
   that will never be taken. No read, write or allocation is implicit. -/
namespace ECMA.Objects.Enums.Erased

abbrev Definitions := List (Units × Atom)

def definitions (members : List Member) : Definitions :=
  members.map (fun m => (m.name, m.initial))

def number (env : Definitions) (name : Units) : Option Integer := do
  let .number i ← env.lookup name | none
  return i

-- References denote constants, never property keys. A string cannot
-- supply a numeric member for a BigInt conversion.
theorem number_iff {env : Definitions} {name : Units} {i : Integer} :
    number env name = some i ↔ env.lookup name = some (.number i) := by
  unfold number
  cases env.lookup name with
  | none => simp
  | some atom => cases atom <;> simp

structure Test (α : Type) where
  left : α
  expected : Atom
  positive : Bool
  deriving DecidableEq

inductive Term (α : Type) where
  | input
  | big (v : Nat)
  | convert (value : α)
  | neg (e : Term α)
  | add (l r : Term α)
  | sub (l r : Term α)
  | scale (left : Bool) (k : Int) (e : Term α)
  deriving DecidableEq

structure Program (α β : Type) where
  tests : List (Test α)
  yes : Term β
  no : Term β
  deriving DecidableEq

def Test.erase (env : Definitions) (t : Test Units) : Option (Test Atom) := do
  return ⟨← env.lookup t.left, t.expected, t.positive⟩

def Term.erase (env : Definitions) : Term Units → Option (Term Integer)
  | .input => some .input
  | .big n => some (.big n)
  | .convert name => do return .convert (← number env name)
  | .neg e => do return .neg (← erase env e)
  | .add l r => do return .add (← erase env l) (← erase env r)
  | .sub l r => do return .sub (← erase env l) (← erase env r)
  | .scale left k e => do return .scale left k (← erase env e)

def Program.erase (env : Definitions) (p : Program Units Units) :
    Option (Program Atom Integer) := do
  return ⟨← p.tests.mapM (Test.erase env), ← p.yes.erase env, ← p.no.erase env⟩

def resolve (value : Option α) : Action α := match value with
  | some a => ret a
  | none => unsupported

def Test.evaluate (lookup : α → Option Atom) (t : Test α) : Action Bool := do
  let found ← resolve (lookup t.left)
  return strictMatch found.value t.expected.value == t.positive

def evaluateAll (lookup : α → Option Atom) : List (Test α) → Action Bool
  | [] => ret true
  | t :: rest => do
    if ← t.evaluate lookup then evaluateAll lookup rest else ret false

def Term.evaluate (lookup : α → Option Integer) (x : Int) : Term α → Action Int
  | .input => ret x
  | .big n => ret n
  | .convert arg => do
    let i ← resolve (lookup arg)
    Enums.convert (Atom.number i).value
  | .neg e => do return -(← evaluate lookup x e)
  | .add l r => do return (← evaluate lookup x l) + (← evaluate lookup x r)
  | .sub l r => do return (← evaluate lookup x l) - (← evaluate lookup x r)
  | .scale left k e => do
    let n ← evaluate lookup x e
    return if left then k * n else n * k

def Program.invoke (lookup : α → Option Atom) (readNumber : β → Option Integer)
    (x : Int) (p : Program α β) : Action Int := do
  if ← evaluateAll lookup p.tests then p.yes.evaluate readNumber x else p.no.evaluate readNumber x

def calls (run : Int → Action Int) : List Int → Action (List Int)
  | [] => ret []
  | x :: tail => do
    let result ← run x
    let rest ← calls run tail
    ret (result :: rest)

variable {env : Definitions}

theorem Test.erase_eq {t : Test Units} {u : Test Atom} (ok : t.erase env = some u) :
    t.evaluate (env.lookup ·) = u.evaluate some := by
  obtain ⟨v, found, eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  simp [evaluate, found]

theorem Term.erase_eq {e : Term Units} {u : Term Integer} (ok : e.erase env = some u)
    (x : Int) : e.evaluate (number env) x = u.evaluate some x := by
  induction e generalizing u with
  | input | big => cases ok; rfl
  | convert name =>
    obtain ⟨i, found, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    simp [evaluate, found]
  | neg e ih | scale _ _ e ih =>
    obtain ⟨a, found, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    simp only [evaluate, ih found]
  | add l r ihl ihr | sub l r ihl ihr =>
    obtain ⟨a, left, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b, right, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    simp only [evaluate, ihl left, ihr right]

theorem evaluateAll_erase {ts : List (Test Units)} {js : List (Test Atom)}
    (ok : ts.mapM (Test.erase env) = some js) :
    evaluateAll (env.lookup ·) ts = evaluateAll some js := by
  induction ts generalizing js with
  | nil => cases ok; rfl
  | cons t ts ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨u, first, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨us, tail, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    simp only [evaluateAll, Test.erase_eq first, ih tail]

theorem Program.erase_eq {p : Program Units Units} {q : Program Atom Integer}
    (ok : p.erase env = some q) (x : Int) :
    p.invoke (env.lookup ·) (number env) x = q.invoke some some x := by
  obtain ⟨tests, checks, rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨yes, left, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨no, right, eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  simp only [invoke, evaluateAll_erase checks, Term.erase_eq left, Term.erase_eq right]

-- The list of occurrences counts repeated references, including in
-- unselected branches. It is stronger than just comparing final values.
def Term.occurrences : Term α → List α
  | .input | .big _ => []
  | .convert a => [a]
  | .neg e | .scale _ _ e => occurrences e
  | .add l r | .sub l r => occurrences l ++ occurrences r

theorem Term.positions {e : Term Units} {u : Term Integer} (ok : e.erase env = some u) :
    e.occurrences.mapM (number env) = some u.occurrences := by
  induction e generalizing u with
  | input | big => cases ok; rfl
  | convert name =>
    obtain ⟨i, found, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    simp [occurrences, found]
  | neg e ih | scale _ _ e ih =>
    obtain ⟨a, found, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact ih (u := a) found
  | add l r ihl ihr | sub l r ihl ihr =>
    obtain ⟨a, left, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b, right, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    simp [occurrences, List.mapM_append, ihl left, ihr right]

theorem test_positions {ts : List (Test Units)} {js : List (Test Atom)}
    (ok : ts.mapM (Test.erase env) = some js) :
    (ts.map Test.left).mapM (env.lookup ·) = some (js.map Test.left) := by
  induction ts generalizing js with
  | nil => cases ok; rfl
  | cons t ts ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨u, first, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨us, tail, eq⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨a, found, value⟩ := Option.bind_eq_some_iff.mp first
    cases value
    cases eq
    simp only [List.map_cons, List.mapM_cons, found, ih tail]
    rfl

def Substituted (env : Definitions) (p : Program Units Units) (q : Program Atom Integer) :=
  (p.tests.map Test.left).mapM (env.lookup ·) = some (q.tests.map Test.left) ∧
  p.yes.occurrences.mapM (number env) = some q.yes.occurrences ∧
  p.no.occurrences.mapM (number env) = some q.no.occurrences

theorem Program.substituted {p : Program Units Units} {q : Program Atom Integer}
    (ok : p.erase env = some q) : Substituted env p q := by
  obtain ⟨tests, checks, rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨yes, left, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨no, right, eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  exact ⟨test_positions checks, Term.positions left, Term.positions right⟩

def Test.answer (t : Test Atom) := (t.left == t.expected) == t.positive

theorem Test.exact (t : Test Atom) (s : Heap) :
    t.evaluate some s = some ⟨s, .ok t.answer, []⟩ := by
  unfold evaluate
  apply bind_ok (xs := []) (ys := []) (t := s) (v := t.left) rfl
  rw [strict_exact]
  rfl

theorem evaluateAll_exact (tests : List (Test Atom)) (s : Heap) :
    evaluateAll some tests s = some ⟨s, .ok (tests.all Test.answer), []⟩ := by
  induction tests with
  | nil => rfl
  | cons t tail ih =>
    rw [List.all_cons]
    apply bind_ok (ys := []) (t.exact s)
    cases h : t.answer
    · rfl
    · exact ih

def Term.summary : Term Integer → Locals.Expr
  | .input => .input
  | .big n => .lit n
  | .convert i => .lit i.val
  | .neg e => .scale (-1) (summary e)
  | .add l r => .add (summary l) (summary r)
  | .sub l r => .sub (summary l) (summary r)
  | .scale _ k e => .scale k (summary e)

theorem Term.exact (e : Term Integer) (x : Int) (s : Heap) :
    e.evaluate some x s = some ⟨s, .ok (e.summary.eval x 0), []⟩ := by
  induction e with
  | input | big => rfl
  | convert i =>
    apply bind_ok (xs := []) (ys := []) (v := i) (t := s) rfl
    rw [convert_integer]
    rfl
  | neg e ih =>
    apply bind_ok (ys := []) ih
    simp [summary, Locals.Expr.eval]
    rfl
  | add l r ihl ihr | sub l r ihl ihr =>
    exact bind_ok (ys := []) ihl (bind_ok (ys := []) ihr rfl)
  | scale left k e ih =>
    apply bind_ok (ys := []) ih
    cases left <;> simp [summary, Locals.Expr.eval, Int.mul_comm] <;> rfl

def Program.summary (p : Program Atom Integer) : Locals.Expr :=
  (if p.tests.all Test.answer then p.yes else p.no).summary

theorem Program.exact (p : Program Atom Integer) (s : Heap) (x : Int) :
    p.invoke some some x s = some ⟨s, .ok (p.summary.eval x 0), []⟩ := by
  apply bind_ok (ys := []) (evaluateAll_exact p.tests s)
  unfold summary
  cases h : p.tests.all Test.answer
  · exact p.no.exact x s
  · exact p.yes.exact x s

structure Typed where
  enumName : Ident
  members : List Member
  name : Ident
  input : Ident
  program : Program Units Units
  clauses : List Locals.Clause
  deriving DecidableEq

structure File where
  name : Ident
  input : Ident
  program : Program Atom Integer
  clauses : List Locals.Clause
  deriving DecidableEq

def Typed.bindings (src : Typed) := definitions src.members

def Typed.erase (src : Typed) : Option File := do
  return ⟨src.name, src.input, ← src.program.erase src.bindings, src.clauses⟩

def Typed.run (src : Typed) (inputs : List Int) :=
  calls (fun x => src.program.invoke (src.bindings.lookup ·) (number src.bindings) x) inputs

def File.run (f : File) (inputs : List Int) := calls (fun x => f.program.invoke some some x) inputs

variable {src : Typed} {f : File}

theorem Typed.aligned (ok : src.erase = some f) :
    src.name = f.name ∧ src.input = f.input ∧ src.clauses = f.clauses ∧
    src.program.erase src.bindings = some f.program := by
  obtain ⟨p,found,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  exact ⟨rfl,rfl,rfl,found⟩

theorem Typed.substituted (ok : src.erase = some f) :
    Substituted src.bindings src.program f.program := Program.substituted (Typed.aligned ok).2.2.2

theorem Typed.run_eq (ok : src.erase = some f) : src.run = f.run := by
  have same := funext (Program.erase_eq (Typed.aligned ok).2.2.2)
  funext inputs
  unfold run File.run
  rw [same]

def File.decision (f : File) : Locals.File :=
  ⟨f.name, some f.input, .ordinary (.literal none f.program.summary), f.clauses⟩

def File.observe (f : File) (x : Int) := f.decision.observe x
def File.holds (f : File) (o : Observation) := f.clauses.all (Locals.Clause.eval o)
def File.verify (f : File) := f.decision.verify
def File.counterexample (f : File) := f.decision.counterexample

theorem File.verify_iff (f : File) :
    f.verify = true ↔ ∀ x, f.holds (f.observe x) = true := f.decision.verify_iff

theorem File.counterexample_correct {o : Observation} (hit : f.counterexample = some o) :
    o = f.observe o.input ∧ f.holds o = false := Locals.File.counterexample_correct hit

theorem File.executed (f : File) (s : Heap) (inputs : List Int) :
    f.run inputs s = some ⟨s, .ok (inputs.map fun x => (f.observe x).result), []⟩ := by
  induction inputs with
  | nil => rfl
  | cons x rest ih =>
    exact bind_ok (ys := []) (f.program.exact s x) (bind_ok (ys := []) ih rfl)

end ECMA.Objects.Enums.Erased
