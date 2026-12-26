import JavaScript
import Refinement

/- Compare the actual emitted functions and guards. Declarations can move
   between versions. Their names identify the tasks, while each call uses
   the slot of the particular version being executed. External calls also
   need their export to survive. A new helper may have no old counterpart. -/
namespace Source.JavaScript
open Primitive Coverage Scalar Comparison

def exportNames (js : List Nat) : List (List Nat) :=
  ((bindings js).getD []).filterMap fun b => if b.exported then some b.name else none

def PreservesExports (left right : List Nat) : Prop :=
  (bindings left).isSome ∧ (bindings right).isSome ∧
    ∀ n ∈ exportNames left, n ∈ exportNames right

instance (left right : List Nat) : Decidable (PreservesExports left right) := by
  unfold PreservesExports
  infer_instance

theorem exported_iff (js n : List Nat) :
    n ∈ exportNames js ↔ (bindings js).any fun bs => bs.any fun b => b.exported && b.name == n := by
  cases h : bindings js <;> simp [exportNames, h, List.mem_filterMap]

theorem PreservesExports.visible {left right : List Nat} (h : PreservesExports left right)
    (n : List Nat) :
    ((bindings left).any fun bs => bs.any fun b => b.exported && b.name == n) →
    ((bindings right).any fun bs => bs.any fun b => b.exported && b.name == n) :=
  fun visible => (exported_iff _ _).mp (h.2.2 n ((exported_iff _ _).mpr visible))

theorem PreservesExports.trans {x y z : List Nat} (h : PreservesExports x y)
    (k : PreservesExports y z) : PreservesExports x z :=
  ⟨h.1, k.2.1, fun n member => k.2.2 n (h.2.2 n member)⟩

theorem PreservesExports.missing {left right n : List Nat}
    (old : n ∈ exportNames left) (lost : n ∉ exportNames right) :
    ¬ PreservesExports left right := fun h => lost (h.2.2 _ old)

variable {ts js : List Nat} {ds : List Decl}

theorem Agrees.typed_iff (a : Agrees ts js ds) :
    TypedProgram ts js ds ↔ Source.TypedProgram ts := by
  refine ⟨?_, a.typed⟩
  intro typed
  refine Source.typed_program (a.correct_iff.mp typed.1) a.read (result_laws_iff.mpr ?_)
  intro t mem
  cases t with
  | guard => trivial
  | pair i j =>
    obtain ⟨_, _, sig, _, total⟩ := typed.2 i j mem
    rw [a.signature_eq] at sig
    intro ps k signature args valid v ran
    rw [signature] at sig
    cases sig
    obtain ⟨_, hv, _, _, only⟩ := total args valid
    exact only v ((a.invoke_eq _ _).trans ran) ▸ hv

theorem Agrees.names (a : Agrees ts js ds) :
    (bindings js).map (List.map Binding.name) = some (ds.map Decl.name) := by
  obtain ⟨_, h, _⟩ := a.shared
  obtain ⟨⟨es, types⟩, read, h⟩ := Option.bind_eq_some_iff.mp h
  by_cases matched : es.map Entry.head = ds.map header
  · rw [a.surface, expectedBindings, entries, read, Option.map_some, Option.map_some, Option.map_some]
    simpa only [Option.some.injEq, List.map_map, Function.comp_def, expected, header] using
      congrArg (List.map Header.name) matched
  · simp [matched, guard] at h
    cases h

namespace Versions

-- The designated callers in this model can invoke implementations and
-- type guards. The postcondition of a pair is its specification.
def Exported (a : Version) (js : List Nat) (t : Task) (name : List Nat) :=
  Named a t name ∧ name ∈ exportNames js

def Same (a b : Version) (left right : List Nat) : Task → Task → Prop
  | .pair i _, .pair k _ => ∃ ps r,
      signatureOf a.text left a.ds i = some (ps, r) ∧
      signatureOf b.text right b.ds k = some (ps, r) ∧
      ∀ xs, Inputs ps xs → invoke a.text left a.ds i xs = invoke b.text right b.ds k xs
  | .guard i, .guard k => ∃ p q,
      guardAtId a.text left a.ds i = some p ∧ guardAtId b.text right b.ds k = some q ∧
      ∀ x, observation p x = observation q x
  | _, _ => False

def Retains (a b : Version) (left right : List Nat) : Task → Task → Prop
  | .pair i j, .pair k l => ∃ ps r,
      signatureOf a.text left a.ds i = some (ps, r) ∧
      signatureOf b.text right b.ds k = some (ps, r) ∧
      ∀ xs, Inputs ps xs → ∀ v, Inputs [r] [v] →
        invoke b.text right b.ds l (xs ++ [v]) = some (.ok (.bool true)) →
        invoke a.text left a.ds j (xs ++ [v]) = some (.ok (.bool true))
  | .guard i, .guard k => Same a b left right (.guard i) (.guard k)
  | _, _ => False

def Matches (a b : Version) (law : Task → Task → Prop) :=
  ∀ n t, Named a t n → ∃ u, Named b u n ∧ law t u

def Equivalent (a b : Version) (left right : List Nat) : Prop :=
  TypedProgram a.text left a.ds ∧ TypedProgram b.text right b.ds ∧
  Matches a b (Same a b left right) ∧ Matches b a (Same b a right left)

-- The first operand is the old version, the second its replacement.
def Refines (a b : Version) (left right : List Nat) : Prop :=
  TypedProgram a.text left a.ds ∧ TypedProgram b.text right b.ds ∧
  Matches a b (Retains a b left right)

def PublicEquivalent (a b : Version) (left right : List Nat) : Prop :=
  Equivalent a b left right ∧ PreservesExports left right ∧ PreservesExports right left

def PublicRefines (a b : Version) (left right : List Nat) : Prop :=
  Refines a b left right ∧ PreservesExports left right

variable {a b : Version} {left right n : List Nat} {t u : Task}

theorem Matches.public {law : Task → Task → Prop}
    (matched : Matches a b law) (exports : PreservesExports left right)
    (first : Exported a left t n) :
    ∃ u, Exported b right u n ∧ law t u := by
  obtain ⟨u, found, same⟩ := matched n t first.1
  exact ⟨u, ⟨found, exports.2.2 n first.2⟩, same⟩

theorem PublicEquivalent.forward (h : PublicEquivalent a b left right)
    (first : Exported a left t n) :
    ∃ u, Exported b right u n ∧ Same a b left right t u :=
  Matches.public h.1.2.2.1 h.2.1 first

theorem PublicEquivalent.backward (h : PublicEquivalent a b left right)
    (second : Exported b right u n) :
    ∃ t, Exported a left t n ∧ Same b a right left u t :=
  Matches.public h.1.2.2.2 h.2.2 second

theorem PublicRefines.forward (h : PublicRefines a b left right)
    (first : Exported a left t n) :
    ∃ u, Exported b right u n ∧ Retains a b left right t u :=
  Matches.public h.1.2.2 h.2 first

end Versions

variable {a b : Version} {left right : List Nat} {t u : Task}

theorem Agrees.same_iff (x : Agrees a.text left a.ds) (y : Agrees b.text right b.ds)
    (ht : t ∈ tasks a.ds) (hu : u ∈ tasks b.ds) :
    Versions.Same a b left right t u ↔ Comparison.Same a b t u := by
  cases t <;> cases u <;> try rfl
  · simp only [Versions.Same, Comparison.Same, x.guard_eq ht, y.guard_eq hu, guard_observation]
  · simp only [Versions.Same, Comparison.Same, x.signature_eq, y.signature_eq, x.invoke_eq,
      y.invoke_eq]

theorem Agrees.retains_iff (x : Agrees a.text left a.ds) (y : Agrees b.text right b.ds)
    (ht : t ∈ tasks a.ds) (hu : u ∈ tasks b.ds) :
    Versions.Retains a b left right t u ↔ Comparison.Retains a b t u := by
  cases t <;> cases u <;> try rfl
  · exact x.same_iff (a := a) (b := b) y ht hu
  · simp only [Versions.Retains, Comparison.Retains, Allows, x.signature_eq, y.signature_eq,
      x.invoke_eq, y.invoke_eq]

private theorem matches_iff {P Q : Task → Task → Prop}
    (laws : ∀ {s t}, s ∈ tasks a.ds → t ∈ tasks b.ds → (P s t ↔ Q s t)) :
    Versions.Matches a b P ↔ Versions.Matches a b Q := by
  constructor
  · intro old n s hs
    obtain ⟨u, hu, h⟩ := old n s hs
    exact ⟨u, hu, (laws hs.1 hu.1).mp h⟩
  · intro new n s hs
    obtain ⟨u, hu, h⟩ := new n s hs
    exact ⟨u, hu, (laws hs.1 hu.1).mpr h⟩

theorem Agrees.equivalent_iff (x : Agrees a.text left a.ds) (y : Agrees b.text right b.ds) :
    Versions.Equivalent a b left right ↔ Source.Equivalent a.text b.text := by
  rw [Versions.Equivalent, x.typed_iff, y.typed_iff,
    matches_iff (a := a) (b := b) (fun h k => x.same_iff (a := a) (b := b) y h k),
    matches_iff (a := b) (b := a) (fun h k => y.same_iff (a := b) (b := a) x h k)]
  constructor
  · rintro ⟨va, vb, f, g⟩
    exact ⟨a.ds, b.ds, ⟨va, x.read⟩, ⟨vb, y.read⟩, f, g⟩
  · intro h
    obtain ⟨va, vb, forward⟩ := h.includes (a := a) (b := b) x.read y.read
    exact ⟨va.1, vb.1, forward, (h.symm.includes (a := b) (b := a) y.read x.read).2.2⟩

theorem Agrees.refines_iff (x : Agrees a.text left a.ds) (y : Agrees b.text right b.ds) :
    Versions.Refines a b left right ↔ Source.Refines b.text a.text := by
  rw [Versions.Refines, x.typed_iff, y.typed_iff,
    matches_iff (a := a) (b := b) (fun h k => x.retains_iff (a := a) (b := b) y h k)]
  constructor
  · rintro ⟨va, vb, retained⟩
    exact ⟨a.ds, b.ds, ⟨va, x.read⟩, ⟨vb, y.read⟩, retained⟩
  · intro h
    obtain ⟨va, vb, retained⟩ := h.extension (a := a) (b := b) x.read y.read
    exact ⟨va.1, vb.1, retained⟩


namespace Versions
variable {n : List Nat} {i j k : Nat} {ps : List Kind} {r : Kind} {xs : List Datum}

-- The equalities in Same cannot be witnessed by two failed executions.
private theorem returns_of_typed (ok : TypedProgram ts js ds) (mem : Task.pair i j ∈ tasks ds)
    (sig : signatureOf ts js ds i = some (ps, r)) (valid : Inputs ps xs) :
    ∃ v, Inputs [r] [v] ∧ Returns ts js ds i j xs v := by
  obtain ⟨_, _, read, _, total⟩ := ok.2 i j mem
  rw [sig] at read
  cases read
  obtain ⟨v, typed, result, _⟩ := total xs valid
  exact ⟨v, typed, result⟩

theorem PublicEquivalent.call (h : PublicEquivalent a b left right)
    (old : Exported a left (.pair i j) n)
    (sig : signatureOf a.text left a.ds i = some (ps, r)) (valid : Inputs ps xs) :
    ∃ k l v, Exported b right (.pair k l) n ∧
      signatureOf b.text right b.ds k = some (ps, r) ∧ Inputs [r] [v] ∧
      Returns a.text left a.ds i j xs v ∧ Returns b.text right b.ds k l xs v := by
  obtain ⟨u, new, law⟩ := h.forward old
  cases u with
  | guard => contradiction
  | pair k l =>
    obtain ⟨_, _, first, second, agree⟩ := law
    rw [sig] at first
    cases first
    obtain ⟨v, typed, one⟩ := returns_of_typed h.1.1 old.1.1 sig valid
    obtain ⟨_, _, two⟩ := returns_of_typed h.1.2.1 new.1.1 second valid
    have eq := agree xs valid
    rw [one.1, two.1] at eq
    cases eq
    exact ⟨k, l, v, new, second, typed, one, two⟩

-- Refinement need not imply equality of implementations. The replacement
-- must return a value accepted by *both* emitted contracts.
theorem PublicRefines.call (h : PublicRefines a b left right)
    (old : Exported a left (.pair i j) n)
    (sig : signatureOf a.text left a.ds i = some (ps, r)) (valid : Inputs ps xs) :
    ∃ k l v, Exported b right (.pair k l) n ∧
      signatureOf b.text right b.ds k = some (ps, r) ∧ Inputs [r] [v] ∧
      Returns b.text right b.ds k l xs v ∧
      invoke a.text left a.ds j (xs ++ [v]) = some (.ok (.bool true)) := by
  obtain ⟨u, new, law⟩ := h.forward old
  cases u with
  | guard => contradiction
  | pair k l =>
    obtain ⟨_, _, first, second, retained⟩ := law
    rw [sig] at first
    cases first
    obtain ⟨v, typed, returned⟩ := returns_of_typed h.1.2.1 new.1.1 second valid
    exact ⟨k, l, v, new, second, typed, returned, retained xs valid v typed returned.2⟩

-- Outside the domain the observation is absent. On an allowed value we
-- obtain a successful call on both sides, including a false answer.
theorem Same.guard (same : Same a b left right (.guard i) (.guard k))
    {p : Predicate} {v : Value} (read : guardAtId a.text left a.ds i = some p)
    (allowed : accepts p.domain v.tag) :
    ∃ q answer, guardAtId b.text right b.ds k = some q ∧ accepts q.domain v.tag ∧
      (callGuard p v).run = some answer ∧ (callGuard q v).run = some answer := by
  obtain ⟨_, q, first, second, agree⟩ := same
  rw [read] at first
  cases first
  obtain ⟨domain, eq⟩ := (guard_observation p q).mpr agree
  refine ⟨q, eval v.tag p.body, second, (domain _).mp allowed, Outcome.run_ret _, ?_⟩
  rw [eq _ allowed]
  exact Outcome.run_ret _

end Versions

end Source.JavaScript
