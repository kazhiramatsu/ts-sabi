import Std

/- A file theorem covers a manifest of declarations, not just an arbitrary
   subset of the proof obligations. The frontend builds the manifest before
   looking up contracts. Names are Unicode scalars in both kinds of binding. -/
namespace Coverage

inductive Binding where
  | function | arrow
  deriving DecidableEq

structure Decl where
  id : Nat
  name : List Nat
  predicate : Bool
  binding : Binding
  parameters : List (List Nat)
  deriving DecidableEq

inductive Task where
  | guard (id : Nat)
  | pair (body post : Nat)
  deriving DecidableEq

def suffix : List Nat := [95, 101, 110, 115, 117, 114, 101, 115] -- _ensures

def slots : Task → List Nat
  | .guard i => [i]
  | .pair i j => [i, j]

def Linked (ds : List Decl) : Task → Prop
  | .guard i => ∃ d ∈ ds, d.id = i ∧ d.predicate = true ∧
      suffix.isSuffixOf d.name = false ∧ d.parameters.length = 1
  | .pair i j =>
      ∃ f ∈ ds, f.id = i ∧ f.predicate = false ∧ suffix.isSuffixOf f.name = false ∧
        ∃ s ∈ ds, s.id = j ∧ s.predicate = false ∧ s.name = f.name ++ suffix ∧
          s.parameters.length = f.parameters.length + 1

instance (ds : List Decl) (t : Task) : Decidable (Linked ds t) := by
  cases t <;> unfold Linked <;> infer_instance

def Covered (ds : List Decl) (ts : List Task) : Prop :=
  ds ≠ [] ∧ (ds.map Decl.id).Nodup ∧ (ds.map Decl.name).Nodup ∧
  (ts.flatMap slots).Nodup ∧ (∀ d ∈ ds, d.id ∈ ts.flatMap slots) ∧
  (∀ t ∈ ts, Linked ds t)

instance (ds : List Decl) (ts : List Task) : Decidable (Covered ds ts) := by
  unfold Covered
  infer_instance

theorem exact_ids {ds : List Decl} {ts : List Task} (h : Covered ds ts) (i : Nat) :
    i ∈ ts.flatMap slots ↔ ∃ d ∈ ds, d.id = i := by
  obtain ⟨_, _, _, _, includes, pairs⟩ := h
  constructor
  · intro hi
    obtain ⟨t, ht, hm⟩ := List.mem_flatMap.mp hi
    have link := pairs t ht
    cases t with
    | guard j =>
      obtain ⟨d, hd, he, _⟩ := link
      simp only [slots, List.mem_singleton] at hm
      exact ⟨d, hd, he.trans hm.symm⟩
    | pair j k =>
      obtain ⟨f, hf, ef, _, _, s, hs, es, _⟩ := link
      simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact ⟨f, hf, ef⟩
      · exact ⟨s, hs, es⟩
  · rintro ⟨d, hd, rfl⟩
    exact includes d hd

theorem task_unique {ts : List Task} (h : (ts.flatMap slots).Nodup)
    {a b : Task} (ha : a ∈ ts) (hb : b ∈ ts)
    {i : Nat} (xa : i ∈ slots a) (xb : i ∈ slots b) : a = b := by
  induction ts with
  | nil => simp at ha
  | cons t ts ih =>
    simp only [List.flatMap_cons, List.nodup_append] at h
    rcases List.mem_cons.mp ha with rfl | ma <;> rcases List.mem_cons.mp hb with rfl | mb
    · rfl
    · exact (h.2.2 _ xa _ (List.mem_flatMap.mpr ⟨_, mb, xb⟩) rfl).elim
    · exact (h.2.2 _ xb _ (List.mem_flatMap.mpr ⟨_, ma, xa⟩) rfl).elim
    · exact ih h.2.1 ma mb

structure Claim where
  task : Task
  law : Prop

def Holds : List Claim → Prop
  | [] => True
  | c :: cs => c.law ∧ Holds cs

theorem holds_iff (cs : List Claim) : Holds cs ↔ ∀ c ∈ cs, c.law := by
  induction cs with
  | nil => simp [Holds]
  | cons c cs ih => simp [Holds, ih]

def Correct (ds : List Decl) (cs : List Claim) : Prop :=
  Covered ds (cs.map Claim.task) ∧ Holds cs

theorem each_declaration {ds : List Decl} {cs : List Claim}
    (h : Correct ds cs) {d : Decl} (hd : d ∈ ds) :
    ∃ c ∈ cs, d.id ∈ slots c.task ∧ Linked ds c.task ∧ c.law ∧
      ∀ other ∈ cs, d.id ∈ slots other.task → other.task = c.task := by
  have hmem := (exact_ids h.1 d.id).mpr ⟨d, hd, rfl⟩
  obtain ⟨t, ht, hs⟩ := List.mem_flatMap.mp hmem
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
  have ht' := List.mem_map_of_mem (f := Claim.task) hc
  obtain ⟨⟨_, _, _, nodup, _, pairs⟩, satisfied⟩ := h
  refine ⟨c, hc, hs, pairs _ ht', (holds_iff _).mp satisfied _ hc, ?_⟩
  intro other ho hslot
  exact task_unique nodup (List.mem_map_of_mem ho) ht' hslot hs

end Coverage
