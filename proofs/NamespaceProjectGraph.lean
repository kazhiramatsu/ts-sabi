import NamespaceProjectRead

namespace ECMA.Namespaces.Project
open Source

/- An accepted order models complete CommonJS initialization before
   clients start. A repeated require shares one initialized module.
   No member can depend on a partially initialized cyclic export. -/
def rank (chunks : List Chunk) (m : Chunk) := (chunks.map Chunk.name).idxOf m.name

def Edge (chunks : List Chunk) (m d : Chunk) : Prop :=
  m ∈ chunks ∧ d ∈ chunks ∧ ∃ r ∈ m.imports, d.name = r.file

def Ordered (chunks : List Chunk) (entry : Chunk) : Prop :=
  chunks.getLast? = some entry ∧ (chunks.map Chunk.name).Nodup ∧
    (∀ m ∈ chunks, ∀ r ∈ m.imports, ∃ d ∈ chunks, d.name = r.file ∧ rank chunks d < rank chunks m) ∧
    ∀ d ∈ chunks, d ≠ entry → ∃ m ∈ chunks, ∃ r ∈ m.imports, d.name = r.file

instance (chunks : List Chunk) (entry : Chunk) : Decidable (Ordered chunks entry) := by
  unfold Ordered
  infer_instance

def findModule (chunks : List Chunk) (name : Ident) := chunks.find? fun m => m.name == name
def Chunk.request (m : Chunk) (x : Ident) := m.imports.find? fun r => r.binding == x

variable {chunks : List Chunk} {entry m d : Chunk} {r : Request}

theorem unique_name {α : Type} {xs : List α} {key : α → Ident} {a b : α}
    (unique : (xs.map key).Nodup) (ha : a ∈ xs) (hb : b ∈ xs) (same : key a = key b) :
    a = b := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at unique
    rcases List.mem_cons.mp ha with rfl | left <;> rcases List.mem_cons.mp hb with rfl | right
    · rfl
    · exact (unique.1 (List.mem_map.mpr ⟨_,right,same.symm⟩)).elim
    · exact (unique.1 (List.mem_map.mpr ⟨_,left,same⟩)).elim
    · exact ih unique.2 left right

theorem Ordered.unique (h : Ordered chunks entry) (hm : m ∈ chunks) (hd : d ∈ chunks)
    (same : m.name = d.name) : m = d := unique_name h.2.1 hm hd same

theorem Chunk.request_mem (ok : m.valid = true) (mem : r ∈ m.imports) :
    m.request r.binding = some r := by
  simp only [Chunk.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  cases found : m.request r.binding with
  | none => exact (List.find?_eq_none.mp found r mem (by simp)).elim
  | some i =>
    have eq := beq_iff_eq.mp (List.find?_some (p := fun w : Request => w.binding == r.binding) found)
    rw [unique_name ok.1.1.1.2 (List.mem_of_find?_eq_some found) mem eq]

theorem Ordered.find (h : Ordered chunks entry) (hd : d ∈ chunks) :
    findModule chunks d.name = some d := by
  cases found : findModule chunks d.name with
  | none => exact (List.find?_eq_none.mp found d hd (by simp)).elim
  | some k =>
    have eq := beq_iff_eq.mp (List.find?_some (p := fun u : Chunk => u.name == d.name) found)
    rw [h.unique (List.mem_of_find?_eq_some found) hd eq]

theorem Ordered.request (h : Ordered chunks entry) (hm : m ∈ chunks) (hr : r ∈ m.imports) :
    ∃ d ∈ chunks, findModule chunks r.file = some d ∧ d.name = r.file ∧
      rank chunks d < rank chunks m ∧ ∀ k ∈ chunks, k.name = r.file → k = d := by
  obtain ⟨owner,mem,eq,earlier⟩ := h.2.2.1 m hm r hr
  exact ⟨owner,mem,eq ▸ h.find mem,eq,earlier,fun _ hk hit => h.unique hk mem (hit.trans eq.symm)⟩

theorem Ordered.decreases (h : Ordered chunks entry) (hmd : Edge chunks m d) :
    rank chunks d < rank chunks m := by
  obtain ⟨hm,hd,i,hi,eq⟩ := hmd
  obtain ⟨_,_,_,_,before,only⟩ := h.request hm hi
  exact (only d hd eq).symm ▸ before

theorem Ordered.acyclic (h : Ordered chunks entry) (x : Chunk) :
    ¬Relation.TransGen (Edge chunks) x x := by
  have decreases : ∀ a b, Relation.TransGen (Edge chunks) a b → rank chunks b < rank chunks a := by
    intro a b edges
    induction edges with
    | single edge => exact h.decreases edge
    | tail _ edge ih => exact Nat.lt_trans (h.decreases edge) ih
  exact fun cycle => Nat.lt_irrefl _ (decreases _ _ cycle)

theorem Ordered.closure (h : Ordered chunks entry) :
    d ∈ chunks ↔ d = entry ∨ Relation.TransGen (Edge chunks) entry d := by
  constructor
  · intro hd
    induction d using (InvImage.wf (fun m => chunks.length - rank chunks m) Nat.lt_wfRel.wf).induction with
    | h d ih =>
      by_cases main : d = entry
      · exact .inl main
      obtain ⟨caller,mem,i,used,file⟩ := h.2.2.2 d hd main
      have edge : Edge chunks caller d := ⟨mem,hd,i,used,file⟩
      have later := h.decreases edge
      have bound : rank chunks d < chunks.length := by
        simpa only [rank,List.length_map] using List.idxOf_lt_length_iff.mpr
          (List.mem_map_of_mem (f := Chunk.name) hd)
      have shorter : chunks.length - rank chunks caller < chunks.length - rank chunks d := by omega
      rcases ih caller shorter mem with rfl | path
      · exact .inr (.single edge)
      · exact .inr (.tail path edge)
  · rintro (rfl | path)
    · exact List.mem_of_getLast? h.1
    · cases path with
      | single edge | tail _ edge => exact edge.2.1

end ECMA.Namespaces.Project
