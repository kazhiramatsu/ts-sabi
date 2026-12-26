import Assessment
import Refinement

/- In a mixed comparison, each original declaration has one finding.
   An equivalence check also reviews the reverse direction so that
   additions are visible. A refinement allows additions. -/
namespace Source.Comparison
open Coverage

inductive Criterion where
  | behavior
  | contract

def Criterion.test : Criterion → Version → Version → Task → Task → Prop
  | .behavior => Same
  | .contract => Retains

def Found (c : Criterion) (a b : Version) (t : Task) : Prop :=
  ∀ n, Named a t n → ∃ u, Named b u n ∧ c.test a b t u

variable {c : Criterion} {a b : Version} {n : List Nat} {t u : Task}

theorem found_iff (va : Verified a) (vb : Verified b) (p : Named a t n) (q : Named b u n) :
    Found c a b t ↔ c.test a b t u := by
  constructor
  · intro ok
    obtain ⟨v, named, law⟩ := ok _ p
    exact named_unique vb named q ▸ law
  · intro law name named
    exact ⟨u, name_unique va p named ▸ q, law⟩

theorem missing_name (p : Named a t n) (missing : ¬ HasName b n) : ¬ Found c a b t := by
  intro ok
  obtain ⟨u, named, _⟩ := ok _ p
  exact missing ⟨u, named.1, named⟩

def Judged (c : Criterion) (a b : Version) (r : Finding) : Prop :=
  match r.status with
  | .proved => Found c a b r.task
  | .refuted => ¬ Found c a b r.task
  | .unknown => True

def Judgments (c : Criterion) (a b : Version) : List Finding → Prop
  | [] => True
  | r :: rs => Judged c a b r ∧ Judgments c a b rs

def Reviewed (c : Criterion) (a b : Version) (rows : List Finding) : Prop :=
  Verified a ∧ Verified b ∧ tasks a.ds = rows.map Finding.task ∧ Judgments c a b rows

variable {rows back : List Finding}

theorem judgments_iff :
    Judgments c a b rows ↔ ∀ r ∈ rows, Judged c a b r := by
  induction rows with
  | nil => simp [Judgments]
  | cons _ _ ih => simp [Judgments, ih]

theorem Reviewed.each (checked : Reviewed c a b rows)
    {d : Decl} (member : d ∈ a.ds) :
    ∃ r ∈ rows, d.id ∈ slots r.task ∧ Linked a.ds r.task ∧ Judged c a b r ∧
      ∀ other ∈ rows, d.id ∈ slots other.task → other = r := by
  obtain ⟨va, _, paired, laws⟩ := checked
  have cover := va.covered
  rw [paired] at cover
  obtain ⟨t, ht, hs⟩ := List.mem_flatMap.mp ((exact_ids cover d.id).mpr ⟨d, member, rfl⟩)
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
  obtain ⟨_, _, _, distinct, _, links⟩ := cover
  exact ⟨r, hr, hs, links _ ht, judgments_iff.mp laws _ hr,
    fun _ hm slot => Finding.unique distinct hm hr slot hs⟩

theorem Reviewed.entry (checked : Reviewed c a b rows) {r : Finding}
    (member : r ∈ rows) (known : r.status ≠ .unknown) :
    r.status = .proved ↔ Found c a b r.task := by
  have sound := judgments_iff.mp checked.2.2.2 _ member
  cases h : r.status <;> simp_all [Judged]

theorem Reviewed.all (checked : Reviewed c a b rows)
    (closed : ∀ r ∈ rows, r.status ≠ .unknown) :
    (∀ n t, Named a t n → ∃ u, Named b u n ∧ c.test a b t u) ↔
      ∀ r ∈ rows, r.status = .proved := by
  constructor
  · intro law r hr
    exact (checked.entry hr (closed _ hr)).mpr (fun n => law n _)
  · intro ok n t ht
    have member := ht.1
    rw [checked.2.2.1] at member
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp member
    exact (checked.entry hr (closed _ hr)).mp (ok _ hr) n ht

theorem Reviewed.refinement (checked : Reviewed .contract a b rows)
    (closed : ∀ r ∈ rows, r.status ≠ .unknown) :
    Refines b.text a.text ↔ ∀ r ∈ rows, r.status = .proved := by
  rw [← checked.all closed]
  exact ⟨fun h => (h.extension checked.1.2 checked.2.1.2).2.2,
    fun h => ⟨_, _, checked.1, checked.2.1, h⟩⟩

theorem Reviewed.equivalence (forward : Reviewed .behavior a b rows)
    (reverse : Reviewed .behavior b a back)
    (doneLeft : ∀ r ∈ rows, r.status ≠ .unknown)
    (doneRight : ∀ r ∈ back, r.status ≠ .unknown) :
    Equivalent a.text b.text ↔
      (∀ r ∈ rows, r.status = .proved) ∧ ∀ r ∈ back, r.status = .proved := by
  rw [← forward.all doneLeft, ← reverse.all doneRight]
  constructor
  · intro h
    exact ⟨(h.includes forward.1.2 reverse.1.2).2.2,
           (h.symm.includes reverse.1.2 forward.1.2).2.2⟩
  · exact fun h => ⟨_, _, forward.1, reverse.1, h.1, h.2⟩

end Source.Comparison

namespace Source.Comparison
variable {a b : Version} {rs : List Finding} {r : Finding}

theorem Reviewed.not_refined (checked : Reviewed .contract a b rs) (member : r ∈ rs)
    (failed : r.status = .refuted) : ¬ Refines b.text a.text := by
  intro h
  apply Status.noConfusion (failed.symm.trans
    ((checked.entry member (by simp [failed])).mpr ?_))
  exact fun n => (h.extension checked.1.2 checked.2.1.2).2.2 n _

theorem Reviewed.not_equivalent (checked : Reviewed .behavior a b rs) (member : r ∈ rs)
    (failed : r.status = .refuted) : ¬ Equivalent a.text b.text := by
  intro h
  apply Status.noConfusion (failed.symm.trans
    ((checked.entry member (by simp [failed])).mpr ?_))
  exact fun n => (h.includes checked.1.2 checked.2.1.2).2.2 n _

end Source.Comparison
