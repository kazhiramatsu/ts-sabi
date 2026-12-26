import ComparisonProof

/- Retain the old interface and strengthen the postconditions. Extra
   verified functions in the replacement are allowed. All comparisons
   range over every well-typed candidate, including candidates that
   neither implementation actually returns. -/
namespace Source.Comparison
open Coverage Scalar

-- Here and in the link table, a is the original and b the replacement.
def Retains (a b : Version) : Task → Task → Prop
  | .pair i j, .pair k l =>
      ∃ ps r, signatureOf a.text a.ds i = some (ps, r) ∧
        signatureOf b.text b.ds k = some (ps, r) ∧
        ∀ args, Inputs ps args → ∀ x, Inputs [r] [x] →
          Allows b.text b.ds l args x → Allows a.text a.ds j args x
  | .guard i, .guard k => Same a b (.guard i) (.guard k)
  | _, _ => False

def Extends (a b : Version) : Prop :=
  ∀ n t, Named a t n → ∃ u, Named b u n ∧ Retains a b t u

variable {a b c : Version} {t u w : Task}

theorem Retains.trans (h : Retains a b t u) (k : Retains b c u w) : Retains a c t w := by
  cases t <;> cases u <;> cases w <;> simp only [Retains] at h k ⊢ <;> try contradiction
  · exact h.trans k
  · obtain ⟨ps, r, first, second, law⟩ := h
    obtain ⟨_, _, middle, last, next⟩ := k
    rw [second] at middle
    cases middle
    exact ⟨ps, r, first, last, fun xs valid x ok accepted =>
      law xs valid x ok (next xs valid x ok accepted)⟩

theorem Extends.trans (h : Extends a b) (k : Extends b c) : Extends a c := by
  intro n t ht
  obtain ⟨u, hu, first⟩ := h _ _ ht
  obtain ⟨w, hw, second⟩ := k _ _ hu
  exact ⟨w, hw, first.trans second⟩

theorem Retains.same (va : Verified a) (vb : Verified b)
    (left : t ∈ tasks a.ds) (right : u ∈ tasks b.ds)
    (unique : UniquelySpecified a.text) (h : Retains a b t u) : Same a b t u := by
  cases t <;> cases u <;> simp only [Retains] at h <;> try contradiction
  · exact h
  · obtain ⟨_, _, sig, sig', law⟩ := h
    exact ⟨_, _, sig, sig', fun _ => replacement (unique.exact_result va.2 left)
      (vb.1.results vb.2 right) sig sig' law⟩

theorem Extends.includes (va : Verified a) (vb : Verified b)
    (unique : UniquelySpecified a.text) (h : Extends a b) : Includes a b := by
  intro n t ht
  obtain ⟨u, hu, law⟩ := h _ _ ht
  exact ⟨u, hu, law.same va vb ht.1 hu.1 unique⟩

theorem Retains.unique (vb : Verified b) (right : u ∈ tasks b.ds)
    (unique : UniqueLaw a.text a.ds t) (h : Retains a b t u) : UniqueLaw b.text b.ds u := by
  cases t <;> cases u <;> simp only [Retains] at h <;> try contradiction
  · obtain ⟨_, read, _, laws⟩ := vb.1.1
    rw [vb.2] at read
    cases read
    exact laws _ right
  · obtain ⟨ps, r, one, two, law⟩ := h
    intro _ _ sig xs ok x y hx hy first second
    rw [two] at sig
    cases sig
    exact unique _ _ one xs ok x y hx hy (law _ ok _ hx first) (law _ ok _ hy second)

end Source.Comparison

namespace Source
open Comparison Coverage

-- The replacement satisfies the original interface.
def Refines (new old : List Nat) : Prop :=
  ∃ ds es, Verified ⟨old, ds⟩ ∧ Verified ⟨new, es⟩ ∧ Extends ⟨old, ds⟩ ⟨new, es⟩

variable {x y z : List Nat} {a b : Version} {t u : Task} {n : List Nat}

theorem Refines.refl (h : TypedProgram x) : Refines x x := by
  obtain ⟨ds, read, _, laws⟩ := h.1
  refine ⟨ds, ds, ⟨h, read⟩, ⟨h, read⟩, ?_⟩
  intro n t ht
  have law := laws _ ht.1
  refine ⟨t, ht, ?_⟩
  cases t with
  | guard i =>
    obtain ⟨p, parse, _⟩ := law
    exact ⟨p, p, parse, parse, fun _ => Iff.rfl, fun _ _ => rfl⟩
  | pair i j =>
    obtain ⟨_, _, sig, _⟩ := law
    exact ⟨_, _, sig, sig, fun _ _ _ _ accepted => accepted⟩

theorem Refines.trans (h : Refines z y) (k : Refines y x) : Refines z x := by
  obtain ⟨ds, es, va, vb, ab⟩ := k
  obtain ⟨fs, gs, v, vc, bc⟩ := h
  have eq : es = fs := Option.some.inj (vb.2.symm.trans v.2)
  subst fs
  exact ⟨ds, gs, va, vc, ab.trans bc⟩

theorem Refines.extension (h : Refines b.text a.text)
    (left : declarationsOf a.text = some a.ds) (right : declarationsOf b.text = some b.ds) :
    Verified a ∧ Verified b ∧ Extends a b := by
  obtain ⟨ds, es, va, vb, ab⟩ := h
  have one : a.ds = ds := Option.some.inj (left.symm.trans va.2)
  have two : b.ds = es := Option.some.inj (right.symm.trans vb.2)
  subst ds es
  exact ⟨va, vb, ab⟩

theorem Refines.names (h : Refines b.text a.text)
    (left : declarationsOf a.text = some a.ds) (right : declarationsOf b.text = some b.ds)
    (has : HasName a n) : HasName b n := by
  obtain ⟨_, _, entry⟩ := has
  obtain ⟨u, named, _⟩ := (h.extension left right).2.2 _ _ entry
  exact ⟨u, named.1, named⟩

theorem Refines.retains (h : Refines b.text a.text)
    (left : declarationsOf a.text = some a.ds) (right : declarationsOf b.text = some b.ds)
    (old : Named a t n) (new : Named b u n) : Retains a b t u := by
  obtain ⟨_, vb, ext⟩ := h.extension left right
  obtain ⟨w, named, law⟩ := ext _ _ old
  exact named_unique vb named new ▸ law

theorem Refines.includes (h : Refines b.text a.text)
    (left : declarationsOf a.text = some a.ds) (right : declarationsOf b.text = some b.ds)
    (unique : UniquelySpecified a.text) : Includes a b := by
  obtain ⟨va, vb, ext⟩ := h.extension left right
  exact ext.includes va vb unique

end Source
