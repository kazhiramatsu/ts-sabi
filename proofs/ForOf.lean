import LoopControl
import ScalarIteration
import NativeArray

/- ECMA-262 (2025) 14.7.5.7 and 23.1.5.1, restricted to dense, stable
   readonly bigint arrays in a pristine realm. next visits increasing
   indices. A normal exhaustion probes once past the last element. An
   early abrupt exit closes the iterator, with no user return hook.
   The specification uses the initialized Array.prototype.reduce from
   23.1.3.24, interpreted by the existing pure array semantics. -/
namespace ECMA.ForOf
open Loops AsyncFunctions

def Valid (xs : List Int) : Prop := Source.Scalar.Element.big.accepts xs

theorem valid_iff (xs : List Int) : Valid xs ↔ xs.length < NativeArray.limit := Iff.rfl

theorem length_exact {xs : List Int} (legal : Valid xs) :
    (JSNumber.fromBig xs.length).toBig? = some (Int.ofNat xs.length) :=
  NativeArray.length_exact xs (decide_eq_true ((valid_iff xs).mp legal))

structure Observation where
  final : Loops.Completion Int
  used : Nat
  closed : Bool
  deriving DecidableEq

def Observation.push (out : Observation) := { out with used := out.used + 1 }

def Observation.pulls (out : Observation) := out.used + if out.closed then 0 else 1

def Observation.accounts (out : Observation) (length : Nat) : Prop :=
  out.used ≤ length ∧
  (out.closed = true → 0 < out.used ∧ out.pulls = out.used) ∧
  (out.closed = false →
    out.used = length ∧ out.pulls = length + 1 ∧ out.final.flow = .normal)

def result (out : Loops.Completion Int) : Option Int :=
  match out.flow with
  | .normal => some out.state
  | .returned y => some y
  | _ => none

abbrev Step := Int → Int → Next Int

-- Operational rules look up the *original array* at the iterator index.
-- Each matching continue, like a normal step, advances by exactly one.
inductive Visits (step : Step) (xs : List Int) : Nat → Int → Observation → Prop
  | exhausted {i a} : xs[i]? = none →
      Visits step xs i a ⟨⟨a, .normal⟩, 0, false⟩
  | advance {i a x b out} : xs[i]? = some x → step a x = .more b →
      Visits step xs (i + 1) b out → Visits step xs i a out.push
  | close {i a x done} : xs[i]? = some x → step a x = .done done →
      Visits step xs i a ⟨done, 1, true⟩

-- Executable traversal of the unconsumed suffix. Its equivalence to
-- indexed visits avoids any arbitrary enumeration or iteration bound.
def walk (step : Step) (a : Int) : List Int → Observation
  | [] => ⟨⟨a, .normal⟩, 0, false⟩
  | x :: xs =>
    match step a x with
    | .more b => (walk step b xs).push
    | .done done => ⟨done, 1, true⟩

section Indexed
variable {step : Step} {xs : List Int} {i : Nat} {a : Int}
  {out other : Observation}

theorem Visits.unique (ran : Visits step xs i a out) (also : Visits step xs i a other) :
    out = other := by
  induction ran generalizing other with
  | exhausted atEnd => cases also <;> grind
  | close key stop => cases also <;> grind
  | advance key go _ ih =>
    cases also with
    | exhausted | close => grind
    | advance key' go' rest =>
      have same := Option.some.inj (key.symm.trans key')
      subst_vars
      cases go.symm.trans go'
      exact congrArg Observation.push (ih rest)

theorem visits_suffix (step : Step) (xs : List Int) (i : Nat) (a : Int)
    (rest : List Int) (suffix : xs.drop i = rest) :
    Visits step xs i a (walk step a rest) := by
  induction rest generalizing i a with
  | nil =>
    have stop : xs[i]? = none := by
      have atHead : xs[i]? = (xs.drop i)[0]? := (List.getElem?_drop (j := 0)).symm
      rw [atHead, suffix]
      rfl
    exact .exhausted stop
  | cons x tail ih =>
    have here : xs[i]? = some x := by
      have atHead : xs[i]? = (xs.drop i)[0]? := (List.getElem?_drop (j := 0)).symm
      rw [atHead, suffix]
      rfl
    have later : xs.drop (i + 1) = tail := by
      rw [← List.drop_drop, suffix]
      rfl
    rw [walk]
    cases decision : step a x with
    | done => exact .close here decision
    | more b => exact .advance here decision (ih _ b later)

theorem visits (step : Step) (xs : List Int) (a : Int) :
    Visits step xs 0 a (walk step a xs) :=
  visits_suffix step xs 0 a xs rfl

theorem visit_iff : Visits step xs i a out ↔ out = walk step a (xs.drop i) := by
  have ran := visits_suffix step xs i a (xs.drop i) rfl
  exact ⟨fun r => r.unique ran, fun h => h.symm ▸ ran⟩

theorem accounts (step : Step) (a : Int) (xs : List Int) :
    (walk step a xs).accounts xs.length := by
  induction xs generalizing a with
  | nil => simp [Observation.accounts, Observation.pulls, walk]
  | cons x xs ih =>
    rw [walk]
    cases step a x with
    | done => simp [Observation.accounts, Observation.pulls]
    | more b =>
      have prev := ih b
      cases decision : (walk step b xs).closed <;>
        simp [Observation.accounts, Observation.pulls, Observation.push, decision] at prev ⊢ <;>
        grind

-- If a chunk closes the iterator, adjoining more input cannot change
-- its execution. Otherwise the second chunk resumes its accumulator.
def Observation.append (out : Observation) (later : Int → Observation) : Observation :=
  if out.closed then out else
    let tail := later out.final.state
    { tail with used := out.used + tail.used }

theorem Observation.push_append (out : Observation) (later : Int → Observation) :
    out.push.append later = (out.append later).push := by
  cases h : out.closed <;> simp [append, push, h, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem walk_append (step : Step) (a : Int) (chunk suffix : List Int) :
    walk step a (chunk ++ suffix) =
      (walk step a chunk).append (fun b => walk step b suffix) := by
  induction chunk generalizing a with
  | nil => simp [walk, Observation.append]
  | cons x chunk ih =>
    simp only [List.cons_append, walk]
    cases step a x with
    | more b => simpa only [ih] using
        (Observation.push_append (walk step b chunk) (fun c => walk step c suffix)).symm
    | done => rfl

-- Stopping early is sound when no element in any remaining suffix
-- could move the specification away from the observed result.
def Good (op : Int → Int → Int) (a x : Int) : Next Int → Prop
  | .more b => b = op a x
  | .done c => result c = some (op a x) ∧ ∀ y, op (op a x) y = op a x

theorem stable_suffix (op : Int → Int → Int) (a : Int) (stable : ∀ y, op a y = a)
    (xs : List Int) : xs.foldl op a = a := by
  induction xs with
  | nil => rfl
  | cons y ys ih => rw [List.foldl_cons, stable, ih]

theorem walk_fold (op : Int → Int → Int) (safe : ∀ a x, Good op a x (step a x))
    (a : Int) (xs : List Int) :
    result (walk step a xs).final = some (xs.foldl op a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    have law := safe a x
    rw [walk, List.foldl_cons]
    cases h : step a x with
    | more b =>
      rw [h] at law
      have same : b = op a x := law
      subst b
      exact ih _
    | done c =>
      rw [h] at law
      obtain ⟨value, stable⟩ := law
      rw [stable_suffix op _ stable]
      exact value

end Indexed

inductive Expression where
  | arithmetic (e : Arithmetic)
  | branch (test : Condition) (yes no : Expression)
  deriving DecidableEq

def Expression.eval (env : Effect.Store) : Expression → Int
  | .arithmetic e => e.eval env
  | .branch test yes no => if test.eval env then yes.eval env else no.eval env

structure Reducer where
  state : Ident
  item : Ident
  seed : Arithmetic
  rhs : Expression
  deriving DecidableEq

def Reducer.initial (r : Reducer) := r.seed.eval (fun _ => 0)

def Reducer.step (r : Reducer) (a x : Int) :=
  r.rhs.eval (Effect.put (Effect.put (fun _ => 0) r.state a) r.item x)

def Reducer.reduction (r : Reducer) (xs : List Int) :=
  Source.Scalar.iterate true (Term.ret r.initial) (Term.ret xs)
    (fun a x => Term.ret (r.step a x))

def Reducer.post (r : Reducer) (xs : List Int) (y : Int) :=
  Term.bind (r.reduction xs) fun expected => Term.ret (strict (.big y) (.big expected))

theorem Reducer.executes (r : Reducer) (xs : List Int) :
    (r.reduction xs).execute = .ok (xs.foldl r.step r.initial) := by
  rw [reduction, Source.Scalar.iterate_success _ _ _ _ _ _
    (Term.execute_ret _) (Term.execute_ret _)]
  suffices fold : ∀ a : Int,
      xs.foldlM (fun b x => (Term.ret (r.step b x)).execute) a =
        Except.ok (xs.foldl r.step a) from fold _
  induction xs with
  | nil => intro a; rfl
  | cons x xs ih =>
    intro a
    rw [List.foldlM_cons, List.foldl_cons, Term.execute_ret]
    exact ih _

theorem Reducer.meets_iff (r : Reducer) (xs : List Int) (y : Int) :
    (r.post xs y).execute = .ok true ↔ y = xs.foldl r.step r.initial := by
  simp [post, Term.execute_bind, executes, Term.execute_ret, Except.bind, strict]

structure Body where
  accumulator : Ident
  item : Ident
  label : Option Ident
  seed : Arithmetic
  code : Block
  deriving DecidableEq

def Body.initial (b : Body) := b.seed.eval (fun _ => 0)

-- The first mutable slot is the accumulator. The iteration element is
-- a fresh read-only binding and disappears before the next call to step.
def Body.frame (b : Body) : Layout := ⟨b.item, b.accumulator, [], []⟩

def Body.resume (b : Body) (c : Loops.Completion Loops.State) : Next Int :=
  route b.label id ⟨c.state.first, c.flow⟩

def Body.step (b : Body) (a x : Int) : Next Int :=
  b.resume (b.code.exec b.frame ⟨x, a, 0⟩)

def Body.safe (b : Body) (r : Reducer) (a x : Int) : Prop :=
  b.code.requires b.frame ⟨x, a, 0⟩ (fun c => Good r.step a x (b.resume c))

theorem Body.safe_iff (b : Body) (r : Reducer) (a x : Int) :
    b.safe r a x ↔ Good r.step a x (b.step a x) :=
  Block.requires_iff _ _ _ _

theorem Body.refines (b : Body) (r : Reducer) (init : b.initial = r.initial)
    (safe : ∀ a x, b.safe r a x) (xs : List Int) :
    result (walk b.step b.initial xs).final = some (xs.foldl r.step r.initial) := by
  rw [walk_fold r.step (fun a x => (b.safe_iff r a x).mp (safe a x)), init]

end ECMA.ForOf
