import Equivalence

/- A client calls implementations by name. A request may contain outputs
   from any earlier calls. Guards take primitive payloads and answer with
   a Boolean. Internal contract functions are never entry points. -/
namespace Source
open Comparison Scalar Coverage Primitive

inductive Request where
  | call (name : List Nat) (args : List Datum)
  | guard (name : List Nat) (value : Value)

namespace Request

def resolve (a : Version) (n : List Nat) : Option Task :=
  (tasks a.ds).find? fun t => decide (Named a t n)

variable {a b : Version} {n : List Nat} {t : Task} {k : Kind} {i j : Nat}
    {p : Predicate} {q : Request} {v : Value} {xs : List Datum}

theorem resolved (va : Verified a) (h : Named a t n) : resolve a n = some t := by
  unfold resolve
  cases found : (tasks a.ds).find? (fun u => decide (Named a u n)) with
  | none => exact ((List.find?_eq_none.mp found) t h.1 (decide_eq_true h)).elim
  | some u =>
    have hit := List.find?_some found
    have named : Named a u n := of_decide_eq_true hit
    rw [named_unique va named h]

-- The interpreter never calls the specification when computing the answer.
def answer (a : Version) : Request → Option Datum
  | .call n args => do
    let some (.pair i _) := resolve a n | none
    let .ok x ← invoke a.text a.ds i args | none
    some x
  | .guard n value => do
    let some (.guard i) := resolve a n | none
    let p ← predicate a.text a.ds i
    (callGuard p value).run.map Datum.bool

inductive Ready (a : Version) : Request → Kind → Prop
  | call {n : List Nat} {i j : Nat} {ps : List Kind} {k : Kind} {xs : List Datum} (named : Named a (.pair i j) n)
      (sig : signatureOf a.text a.ds i = some (ps, k)) (valid : Inputs ps xs) :
      Ready a (.call n xs) k
  | guard {n : List Nat} {i : Nat} {p : Predicate} {v : Value} (named : Named a (.guard i) n)
      (read : predicate a.text a.ds i = some p) (valid : v.Valid)
      (domain : accepts p.domain v.tag) : Ready a (.guard n v) .bool

-- The specification relation uses the postcondition or the target type of
-- a guard. In particular it never evaluates the body of an ordinary call.
def Specifies (a : Version) : Request → Datum → Prop
  | .call n args, result => ∃ i j, resolve a n = some (.pair i j) ∧
      Allows a.text a.ds j args result
  | .guard n x, result => ∃ i p b, resolve a n = some (.guard i) ∧
      predicate a.text a.ds i = some p ∧ result = .bool b ∧
      (b = true ↔ accepts p.target x.tag)

theorem call_answer (va : Verified a) (named : Named a (.pair i j) n) :
    answer a (.call n xs) = (invoke a.text a.ds i xs).bind Except.toOption := by
  simp only [answer, resolved va named]
  cases invoke a.text a.ds i xs with
  | none => rfl
  | some r => cases r <;> rfl

theorem guard_answer (va : Verified a) (named : Named a (.guard i) n)
    (read : predicate a.text a.ds i = some p) :
    answer a (.guard n v) = some (.bool (eval v.tag p.body)) := by
  simp only [answer, resolved va named, read, Option.bind_eq_bind, Option.bind_some,
    callGuard, Outcome.run_ret, Option.map_some]

theorem Ready.total (va : Verified a) (h : Ready a q k) :
    ∃ x, answer a q = some x ∧ Inputs [k] [x] ∧ Specifies a q x := by
  cases h with
  | @call n i j ps k args named sig valid =>
    obtain ⟨_, _, found, _, _, total⟩ := va.1.results va.2 named.1
    rw [sig] at found
    cases found
    obtain ⟨x, ret, typed, _⟩ := total _ valid
    refine ⟨x, ?_, typed, i, j, resolved va named, ret.2⟩
    rw [call_answer va named, ret.1]
    rfl
  | @guard n i p v named read valid domain =>
    obtain ⟨_, parsed, _, laws⟩ := va.1.1
    rw [va.2] at parsed
    cases parsed
    have correct : GuardCorrect a.text a.ds i := laws _ named.1
    exact ⟨_, guard_answer va named read, .bool _ .nil, i, p, _,
      resolved va named, read, rfl, (guard_correct read).mpr correct _ domain⟩

theorem Ready.transfer (va : Verified a) (vb : Verified b) (incl : Includes a b)
    (h : Ready a q k) : Ready b q k ∧ answer a q = answer b q := by
  cases h with
  | @call n i j ps k args named sig valid =>
    obtain ⟨t, target, same⟩ := incl _ _ named
    cases t with
    | guard => contradiction
    | pair m r =>
      obtain ⟨_, _, first, second, law⟩ := same
      rw [sig] at first
      cases first
      refine ⟨.call target second valid, ?_⟩
      rw [call_answer va named, call_answer vb target, law _ valid]
  | @guard n i p v named read valid domain =>
    obtain ⟨t, target, same⟩ := incl _ _ named
    cases t with
    | pair => contradiction
    | guard m =>
      obtain ⟨_, _, first, second, allowed, law⟩ := same
      rw [read] at first
      cases first
      refine ⟨.guard target second valid ((allowed _).mp domain), ?_⟩
      rw [guard_answer va named read, guard_answer vb target second, law _ domain]

theorem Ready.exact (unique : UniquelySpecified a.text) (read : declarationsOf a.text = some a.ds)
    (h : Ready a q k) {x : Datum} (valid : Inputs [k] [x]) :
    Specifies a q x ↔ answer a q = some x := by
  have va : Verified a := ⟨unique.1, read⟩
  obtain ⟨y, actual, typed, post⟩ := h.total va
  rw [actual, Option.some.injEq]
  refine ⟨fun claim => ?_, fun eq => eq ▸ post⟩
  cases h with
  | call named sig args =>
    simp only [Specifies, resolved va named, Option.some.injEq, Task.pair.injEq] at claim post
    obtain ⟨_, _, ⟨rfl, rfl⟩, left⟩ := post
    obtain ⟨_, _, ⟨rfl, rfl⟩, right⟩ := claim
    have one : SingleValued a.text a.ds _ _ := unique_laws_iff.mp (unique.2 _ read) _ named.1
    exact one _ _ sig _ args _ _ typed valid left right
  | guard named parse ok domain =>
    simp only [Specifies, resolved va named, Option.some.injEq, Task.guard.injEq] at claim post
    obtain ⟨_, _, b, rfl, first, rfl, left⟩ := post
    obtain ⟨_, _, c, rfl, second, rfl, right⟩ := claim
    rw [first] at second
    cases second
    exact congrArg Datum.bool (Bool.eq_iff_iff.mpr (left.trans right.symm))

end Request
end Source
