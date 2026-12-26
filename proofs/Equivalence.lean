import TotalSpecification

/- Behavioral comparison is separate from contract satisfaction. Two
   checked implementations of the same weak contract can return different
   values. Compare their original source semantics, matching declarations
   by the name of each implementation or guard, in both directions. -/
namespace Source.Comparison
open Coverage Scalar Primitive

structure Version where
  text : List Nat
  ds : List Decl

def Verified (v : Version) := TypedProgram v.text ∧ declarationsOf v.text = some v.ds

def entry : Task → Nat
  | .guard i | .pair i _ => i

theorem entry_slot (t : Task) : entry t ∈ slots t := by cases t <;> simp [slots, entry]

def Named (v : Version) (t : Task) (name : List Nat) : Prop :=
  t ∈ tasks v.ds ∧ ∃ d ∈ v.ds, d.id = entry t ∧ d.name = name

instance (v : Version) (t : Task) (name : List Nat) : Decidable (Named v t name) := by
  unfold Named
  infer_instance

def HasName (v : Version) (name : List Nat) : Prop :=
  ∃ t ∈ tasks v.ds, Named v t name

instance (v : Version) (name : List Nat) : Decidable (HasName v name) := by
  unfold HasName
  infer_instance

variable {a b c : Version} {t u w : Task} {name other : List Nat}

theorem Verified.covered (v : Verified a) : Covered a.ds (tasks a.ds) := by
  obtain ⟨_, h, covered, _⟩ := v.1.1
  rw [v.2] at h
  cases h
  exact covered

theorem Verified.named (v : Verified a) (ht : t ∈ tasks a.ds) : ∃ n, Named a t n := by
  have inIds := List.mem_flatMap.mpr (show ∃ s ∈ tasks a.ds, entry t ∈ slots s from
    ⟨t, ht, entry_slot t⟩)
  obtain ⟨d, hd, eq⟩ := (exact_ids v.covered _).mp inIds
  exact ⟨d.name, ht, d, hd, eq, rfl⟩

theorem name_unique (v : Verified a) (p : Named a t name) (q : Named a t other) :
    name = other := by
  obtain ⟨_, d, hd, key, rfl⟩ := p
  obtain ⟨_, e, he, key', rfl⟩ := q
  exact congrArg Decl.name (same_declaration v.covered.2.1 hd he (key.trans key'.symm))

private theorem byName {ds : List Decl} {d e : Decl} (distinct : (ds.map Decl.name).Nodup)
    (hd : d ∈ ds) (he : e ∈ ds) (same : d.name = e.name) : d = e := by
  induction ds with
  | nil => simp at hd
  | cons _ ds ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp hd with rfl | left <;> rcases List.mem_cons.mp he with rfl | right
    · rfl
    · exact (distinct.1 (List.mem_map.mpr ⟨_, right, same.symm⟩)).elim
    · exact (distinct.1 (List.mem_map.mpr ⟨_, left, same⟩)).elim
    · exact ih distinct.2 left right

theorem named_unique (v : Verified a) (p : Named a t name) (q : Named a u name) : t = u := by
  obtain ⟨ht, d, hd, key, rfl⟩ := p
  obtain ⟨hu, e, he, key', eq⟩ := q
  obtain rfl := byName v.covered.2.2.1 he hd eq
  apply task_unique v.covered.2.2.2.1 ht hu (entry_slot t)
  rw [← key, key']
  exact entry_slot u

def SameGuard (p q : Predicate) : Prop :=
  (∀ x, accepts p.domain x ↔ accepts q.domain x) ∧
    ∀ x, accepts p.domain x → eval x p.body = eval x q.body

def guardCheck (p q : Predicate) : Bool :=
  assign p.domain q.domain && assign q.domain p.domain &&
    (members p.domain).all (fun x => eval x p.body == eval x q.body)

theorem guard_check (p q : Predicate) : guardCheck p q = true ↔ SameGuard p q := by
  simp only [guardCheck, Bool.and_eq_true, assign_spec, List.all_eq_true, members_spec,
    beq_iff_eq, SameGuard]
  exact and_congr_left' ⟨fun h x => ⟨h.1 x, h.2 x⟩, fun h =>
    ⟨fun x => (h x).mp, fun x => (h x).mpr⟩⟩

def Same (a b : Version) : Task → Task → Prop
  | .pair i _, .pair k _ =>
      ∃ ps result, signatureOf a.text a.ds i = some (ps, result) ∧
        signatureOf b.text b.ds k = some (ps, result) ∧
        ∀ args, Inputs ps args → invoke a.text a.ds i args = invoke b.text b.ds k args
  | .guard i, .guard k =>
      ∃ p q, predicate a.text a.ds i = some p ∧ predicate b.text b.ds k = some q ∧
        SameGuard p q
  | _, _ => False

def Includes (a b : Version) : Prop :=
  ∀ n s, Named a s n → ∃ t, Named b t n ∧ Same a b s t

theorem Same.symm (h : Same a b t u) : Same b a u t := by
  cases t <;> cases u <;> simp only [Same] at h ⊢
  · obtain ⟨p, q, one, two, domain, law⟩ := h
    exact ⟨q, p, two, one, fun x => (domain x).symm,
      fun x ok => (law x ((domain x).mpr ok)).symm⟩
  · obtain ⟨ps, k, one, two, law⟩ := h
    exact ⟨ps, k, two, one, fun xs ok => (law xs ok).symm⟩

theorem Same.trans (h : Same a b t u) (k : Same b c u w) : Same a c t w := by
  cases t <;> cases u <;> cases w <;> simp only [Same] at h k ⊢ <;> try contradiction
  · obtain ⟨p, q, one, two, domain, law⟩ := h
    obtain ⟨_, r, middle, last, another, result⟩ := k
    rw [two] at middle
    cases middle
    exact ⟨p, r, one, last, fun x => (domain x).trans (another x),
      fun x ok => (law x ok).trans (result x ((domain x).mp ok))⟩
  · obtain ⟨ps, ty, one, two, law⟩ := h
    obtain ⟨_, _, middle, last, result⟩ := k
    rw [two] at middle
    cases middle
    exact ⟨ps, ty, one, last, fun xs ok => (law xs ok).trans (result xs ok)⟩

theorem Includes.trans (h : Includes a b) (k : Includes b c) : Includes a c := by
  intro n s hs
  obtain ⟨t, ht, first⟩ := h _ _ hs
  obtain ⟨u, hu, second⟩ := k _ _ ht
  exact ⟨u, hu, first.trans second⟩

end Source.Comparison

namespace Source
open Coverage Comparison

def Equivalent (x y : List Nat) : Prop :=
  ∃ ds es, Verified ⟨x, ds⟩ ∧ Verified ⟨y, es⟩ ∧
    Includes ⟨x, ds⟩ ⟨y, es⟩ ∧ Includes ⟨y, es⟩ ⟨x, ds⟩

variable {x y z : List Nat} {a b : Version} {name : List Nat} {t u : Task}

theorem Equivalent.refl (h : TypedProgram x) : Equivalent x x := by
  obtain ⟨ds, read, _, laws⟩ := h.1
  have refl : Includes ⟨x, ds⟩ ⟨x, ds⟩ := by
    intro n t ht
    refine ⟨t, ht, ?_⟩
    have law := laws _ ht.1
    cases t with
    | guard i =>
      obtain ⟨p, parse, _⟩ := law
      exact ⟨p, p, parse, parse, fun _ => Iff.rfl, fun _ _ => rfl⟩
    | pair i j =>
      obtain ⟨ps, result, sig, _⟩ := law
      exact ⟨_, _, sig, sig, fun _ _ => rfl⟩
  exact ⟨ds, ds, ⟨h, read⟩, ⟨h, read⟩, refl, refl⟩

theorem Equivalent.symm (h : Equivalent x y) : Equivalent y x := by
  obtain ⟨ds, es, a, b, ab, ba⟩ := h
  exact ⟨es, ds, b, a, ba, ab⟩

theorem Equivalent.trans (h : Equivalent x y) (k : Equivalent y z) : Equivalent x z := by
  obtain ⟨ds, es, a, b, ab, ba⟩ := h
  obtain ⟨fs, gs, c, d, cd, dc⟩ := k
  have eq : es = fs := Option.some.inj (b.2.symm.trans c.2)
  subst fs
  exact ⟨ds, gs, a, d, ab.trans cd, dc.trans ba⟩

theorem Equivalent.includes (h : Equivalent a.text b.text)
    (left : declarationsOf a.text = some a.ds) (right : declarationsOf b.text = some b.ds) :
    Verified a ∧ Verified b ∧ Includes a b := by
  obtain ⟨ds, es, va, vb, ab, _⟩ := h
  have one : a.ds = ds := Option.some.inj (left.symm.trans va.2)
  have two : b.ds = es := Option.some.inj (right.symm.trans vb.2)
  subst ds es
  exact ⟨va, vb, ab⟩

theorem Equivalent.agreement (h : Equivalent a.text b.text)
    (left : declarationsOf a.text = some a.ds) (right : declarationsOf b.text = some b.ds)
    (first : Named a t name) (second : Named b u name) : Same a b t u := by
  obtain ⟨_, vb, forward⟩ := h.includes left right
  obtain ⟨v, found, same⟩ := forward _ _ first
  exact named_unique vb found second ▸ same

theorem Equivalent.names (h : Equivalent a.text b.text)
    (left : declarationsOf a.text = some a.ds) (right : declarationsOf b.text = some b.ds)
    (has : HasName a name) : HasName b name := by
  obtain ⟨s, _, one⟩ := has
  obtain ⟨t, found, _⟩ := (h.includes left right).2.2 _ _ one
  exact ⟨t, found.1, found⟩

end Source

namespace Source.Comparison
open Coverage Scalar Primitive

structure Link where
  name : List Nat
  oldTask : Task
  newTask : Task
  deriving DecidableEq

def Covers (a b : Version) (links : List Link) : Prop :=
  (∀ t ∈ tasks a.ds, ∃ p ∈ links, p.oldTask = t) ∧
  (∀ u ∈ tasks b.ds, ∃ p ∈ links, p.newTask = u) ∧
  ∀ p ∈ links, Named a p.oldTask p.name ∧ Named b p.newTask p.name

instance (a b : Version) (links : List Link) : Decidable (Covers a b links) := by
  unfold Covers
  infer_instance

def Agreements (a b : Version) : List Link → Prop
  | [] => True
  | p :: ps => Same a b p.oldTask p.newTask ∧ Agreements a b ps

variable {a b : Version} {links : List Link}

theorem agreements_iff : Agreements a b links ↔ ∀ p ∈ links, Same a b p.oldTask p.newTask := by
  induction links with
  | nil => simp [Agreements]
  | cons _ _ ih => simp [Agreements, ih]

theorem equivalent_iff (va : Verified a) (vb : Verified b) (coverage : Covers a b links) :
    Equivalent a.text b.text ↔ Agreements a b links := by
  obtain ⟨left, right, paired⟩ := coverage
  rw [agreements_iff]
  constructor
  · intro eq p member
    exact eq.agreement va.2 vb.2 (paired _ member).1 (paired _ member).2
  · intro proved
    refine ⟨_, _, va, vb, ?_, ?_⟩
    · intro name t named
      obtain ⟨p, hp, rfl⟩ := left _ named.1
      obtain ⟨old, new⟩ := paired _ hp
      exact ⟨_, name_unique va old named ▸ new, proved p hp⟩
    · intro name t named
      obtain ⟨p, hp, rfl⟩ := right _ named.1
      obtain ⟨old, new⟩ := paired _ hp
      exact ⟨_, name_unique vb new named ▸ old, (proved p hp).symm⟩

end Source.Comparison
