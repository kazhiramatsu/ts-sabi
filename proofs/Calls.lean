import Coverage
import Countdown

/- The module contains only function declarations and const-bound arrows.
   Initialization creates bindings, without evaluating any function body.
   Body evaluation is allowed only after module initialization. -/
namespace Calls
open Coverage

def install (env : List Decl) (d : Decl) : List Decl :=
  match d.binding with
  | .function => env
  | .arrow => d :: env

def load (ds : List Decl) : List Decl :=
  ds.foldl install (ds.filter fun d => decide (d.binding = .function))

theorem install_iff (d : Decl) (ds env : List Decl) :
    d ∈ ds.foldl install env ↔ d ∈ env ∨ d ∈ ds ∧ d.binding = .arrow := by
  induction ds generalizing env with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    cases h : x.binding <;> simp [install, h] <;> grind

theorem ready (d : Decl) (ds : List Decl) : d ∈ load ds ↔ d ∈ ds := by
  rw [load, install_iff, List.mem_filter]
  cases d.binding <;> simp

structure Graph where
  order : List Nat
  edges : List (Nat × Nat)
  countdowns : List Nat

def Callable (ds : List Decl) (i : Nat) : Prop :=
  ∃ d ∈ ds, d.id = i ∧ suffix.isSuffixOf d.name = false

instance (ds : List Decl) (i : Nat) : Decidable (Callable ds i) := by
  unfold Callable
  infer_instance

def Valid (ds : List Decl) (g : Graph) : Prop :=
  g.order.Nodup ∧
  (∀ d ∈ ds, d.id ∈ g.order) ∧ (∀ i ∈ g.order, i ∈ ds.map Decl.id) ∧
  (∀ e ∈ g.edges, Callable ds e.1 ∧ Callable ds e.2 ∧ g.order.idxOf e.2 < g.order.idxOf e.1) ∧
  (∀ i ∈ g.countdowns, Callable ds i ∧ ∃ d ∈ ds, d.id = i ∧ d.predicate = false)

instance (ds : List Decl) (g : Graph) : Decidable (Valid ds g) := by
  unfold Valid
  infer_instance

-- Only countdown frames inspect their bigint argument. An ordinary
-- nested call may pass an arbitrary argument, even a larger one.
structure Frame where
  id : Nat
  argument : Int

inductive Nested (g : Graph) : Frame → Frame → Prop where
  | call (caller callee : Frame) (edge : (caller.id, callee.id) ∈ g.edges) :
      Nested g callee caller
  | previous (i : Nat) (n : Int) (member : i ∈ g.countdowns) (positive : 0 < n) :
      Nested g ⟨i, n-1⟩ ⟨i, n⟩

def rank (g : Graph) (f : Frame) := (g.order.idxOf f.id, f.argument.toNat)

theorem well_founded {ds : List Decl} {g : Graph} (h : Valid ds g) :
    WellFounded (Nested g) := by
  obtain ⟨_, _, _, edges, _⟩ := h
  apply Subrelation.wf _ (InvImage.wf (rank g) (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)
  intro inner outer chain
  cases chain with
  | call caller callee edge => exact Prod.Lex.left _ _ (edges _ edge).2.2
  | previous i n _ positive => exact Prod.Lex.right _ (Outcome.decreases n positive)

theorem no_infinite_calls {ds : List Decl} {g : Graph} (h : Valid ds g)
    (calls : Nat → Frame) : ¬ ∀ i, Nested g (calls (i+1)) (calls i) := by
  intro chain
  have impossible (f : Frame) : ∀ i, calls i ≠ f := by
    induction f using (well_founded h).induction with
    | h f ih =>
      rintro i rfl
      exact ih _ (chain i) (i+1) rfl
  exact impossible (calls 0) 0 rfl

theorem resolves {ds : List Decl} {g : Graph} (h : Valid ds g)
    {inner outer : Frame} (call : Nested g inner outer) :
    ∃ d ∈ load ds, d.id = inner.id ∧ suffix.isSuffixOf d.name = false := by
  simp only [ready]
  obtain ⟨_, _, _, edges, recs⟩ := h
  cases call with
  | call _ _ edge => exact (edges _ edge).2.1
  | previous i _ member _ => exact (recs i member).1

theorem verified_callee {ds : List Decl} {g : Graph} {cs : List Claim}
    (valid : Valid ds g) (verified : Correct ds cs)
    {inner outer : Frame} (call : Nested g inner outer) :
    ∃ c ∈ cs, inner.id ∈ slots c.task ∧ c.law := by
  obtain ⟨d, hd, he, _⟩ := resolves valid call
  obtain ⟨c, hc, hs, _, hp, _⟩ := each_declaration verified ((ready _ _).mp hd)
  exact ⟨c, hc, he ▸ hs, hp⟩

end Calls
