import ProjectModule

/- A certificate supplies the modules in dependency order. Verify each
   import against the actual exports of an earlier module and ensure the
   list has exactly the modules reachable from the designated entry. -/
namespace Source.Project

def Imports (m d : Module) : Prop :=
  ∃ i ∈ m.imports.getD [], i.file = d.name

instance (m d : Module) : Decidable (Imports m d) := by
  unfold Imports
  infer_instance

def Edge (modules : List Module) (m d : Module) : Prop :=
  m ∈ modules ∧ d ∈ modules ∧ Imports m d

inductive Reachable (modules : List Module) (entry : List Nat) : Module → Prop
  | root {m} (member : m ∈ modules) (main : m.name = entry) : Reachable modules entry m
  | step {m d} (seen : Reachable modules entry m) (edge : Edge modules m d) :
      Reachable modules entry d

def rank (modules : List Module) (m : Module) : Nat :=
  (modules.map Module.name).idxOf m.name

def Linked (modules : List Module) (entry : List Nat) : Prop :=
  (modules.map Module.name).getLast? = some entry ∧
  (modules.map Module.name).Nodup ∧
  (∀ m ∈ modules, m.Valid) ∧
  (∀ m ∈ modules, ∀ i ∈ m.imports.getD [], ∃ d ∈ modules,
    d.name = i.file ∧ rank modules d < rank modules m ∧ ∀ n ∈ i.names, n ∈ d.exports) ∧
  (∀ d ∈ modules, d.name ≠ entry → ∃ m ∈ modules, Imports m d)

instance (modules : List Module) (entry : List Nat) : Decidable (Linked modules entry) := by
  unfold Linked
  infer_instance

variable {modules : List Module} {entry n : List Nat} {m d : Module} {i : Import}

theorem Linked.valid (h : Linked modules entry) (hm : m ∈ modules) : m.Valid := h.2.2.1 m hm

theorem Linked.entry_mem (h : Linked modules entry) : ∃ m ∈ modules, m.name = entry :=
  List.mem_map.mp (List.mem_of_getLast? h.1)

theorem Linked.nonempty (h : Linked modules entry) : modules ≠ [] := by
  obtain ⟨_, member, _⟩ := h.entry_mem
  exact List.ne_nil_of_mem member

-- Keys can be module names or the names in a single import declaration.
-- Disjointness of all the key lists gives a unique source for every key.
private theorem unique_owner {α β : Type} {xs : List α} {keys : α → List β} {x y : α} {k : β}
    (distinct : (xs.flatMap keys).Nodup)
    (hx : x ∈ xs) (hy : y ∈ xs) (kx : k ∈ keys x) (ky : k ∈ keys y) : x = y := by
  induction xs with
  | nil => cases hx
  | cons z zs ih =>
    rw [List.flatMap_cons, List.nodup_append] at distinct
    rcases List.mem_cons.mp hx with rfl | left <;> rcases List.mem_cons.mp hy with rfl | right
    · rfl
    · exact (distinct.2.2 _ kx _ (List.mem_flatMap.mpr ⟨_, right, ky⟩) rfl).elim
    · exact (distinct.2.2 _ ky _ (List.mem_flatMap.mpr ⟨_, left, kx⟩) rfl).elim
    · exact ih distinct.2.1 left right

theorem Linked.unique (h : Linked modules entry) (hm : m ∈ modules) (hd : d ∈ modules)
    (same : m.name = d.name) : m = d := by
  apply unique_owner (keys := fun f : Module => [f.name]) (k := m.name) _ hm hd
  · exact List.mem_cons_self
  · exact List.mem_singleton.mpr same
  · simpa only [List.map_eq_flatMap] using h.2.1

theorem Linked.resolve (h : Linked modules entry) (hm : m ∈ modules)
    (hi : i ∈ m.imports.getD []) (hn : n ∈ i.names) :
    ∃ d ∈ modules, d.name = i.file ∧ n ∈ d.exports ∧
      ∀ other ∈ modules, other.name = i.file → other = d := by
  obtain ⟨d, hd, key, _, visible⟩ := h.2.2.2.1 m hm i hi
  exact ⟨d, hd, key, visible n hn, fun _ ho eq => h.unique ho hd (eq.trans key.symm)⟩

-- A namespace call is justified by both an occurrence in the unmodified
-- source and a unique earlier module exporting that same property.
theorem Linked.qualified (h : Linked modules entry) (hm : m ∈ modules)
    {base file : Access.Id} (binding : m.preamble.bind namespaceBinding = some (base,file)) :
    ∃ names, m.imports = some [⟨file,names⟩] ∧ m.body = Access.erase base m.rawBody ∧
      Access.Checked base m.rawBody names ∧
      ∀ name ∈ names,
        (∃ before after, programLex m.rawBody = some (before ++
          .word base :: .punct 46 :: .word name :: .punct 40 :: after)) ∧
        ∃ d ∈ modules, d.name = file ∧ name ∈ d.exports ∧ rank modules d < rank modules m ∧
          ∀ other ∈ modules, other.name = file → other = d := by
  obtain ⟨names,imps,body,checked⟩ := (h.valid hm).prelude.qualified binding
  refine ⟨names,imps,body,checked,?_⟩
  intro name mem
  have listed : (⟨file,names⟩ : Import) ∈ m.imports.getD [] := by simp [imps]
  obtain ⟨d,hd,owner,lower,visible⟩ := h.2.2.2.1 m hm _ listed
  exact ⟨checked.used mem,d,hd,owner,visible name mem,lower,
    fun _ ho key => h.unique ho hd (key.trans owner.symm)⟩

-- A local imported name identifies its origin even without a module
-- specifier at the call site.
def Imported (m d : Module) (n : List Nat) : Prop :=
  ∃ i ∈ m.imports.getD [], i.file = d.name ∧ n ∈ i.names

instance (m d : Module) (n : List Nat) : Decidable (Imported m d n) := by
  unfold Imported
  infer_instance

theorem Linked.resolve_name (h : Linked modules entry) (hm : m ∈ modules)
    (hn : n ∈ m.importNames) :
    ∃ d ∈ modules, Imported m d n ∧ n ∈ d.exports ∧
      ∀ other ∈ modules, Imported m other n → other = d := by
  obtain ⟨i, hi, inside⟩ := List.mem_flatMap.mp hn
  obtain ⟨d, hd, key, visible, only⟩ := h.resolve hm hi inside
  refine ⟨d, hd, ⟨i, hi, key.symm, inside⟩, visible, ?_⟩
  rintro other ho ⟨j, hj, file, name⟩
  have eq : j = i := unique_owner (keys := Import.names)
    (h.valid hm).imports_nodup hj hi name inside
  subst j
  exact only other ho file.symm

theorem Linked.decreases (h : Linked modules entry) (edge : Edge modules m d) :
    rank modules d < rank modules m := by
  obtain ⟨hm, hd, i, hi, file⟩ := edge
  obtain ⟨target, member, key, before, _⟩ := h.2.2.2.1 m hm i hi
  have eq := h.unique member hd (key.trans file)
  exact eq ▸ before

theorem Linked.well_founded (h : Linked modules entry) :
    WellFounded (fun d m => Edge modules m d) :=
  Subrelation.wf (fun edge => h.decreases edge)
    (InvImage.wf (rank modules) Nat.lt_wfRel.wf)

theorem Linked.path_decreases (h : Linked modules entry)
    (path : Relation.TransGen (Edge modules) m d) :
    rank modules d < rank modules m := by
  induction path with
  | single edge => exact h.decreases edge
  | tail _ edge ih => exact Nat.lt_trans (h.decreases edge) ih

theorem Linked.acyclic (h : Linked modules entry) (m : Module) :
    ¬ Relation.TransGen (Edge modules) m m :=
  fun cycle => Nat.lt_irrefl _ (h.path_decreases cycle)

theorem Reachable.member (path : Reachable modules entry m) : m ∈ modules := by
  cases path with
  | root member _ => exact member
  | step _ edge => exact edge.2.1

-- For a non-entry module a later importer exists. Following importers
-- toward the entry strictly decreases the number of remaining positions.
theorem Linked.reachable (h : Linked modules entry) (hm : m ∈ modules) :
    Reachable modules entry m := by
  induction m using (InvImage.wf (fun m => modules.length - rank modules m) Nat.lt_wfRel.wf).induction with
  | h m ih =>
    by_cases main : m.name = entry
    · exact .root hm main
    obtain ⟨caller, member, dependency⟩ := h.2.2.2.2 m hm main
    have edge : Edge modules caller m := ⟨member, hm, dependency⟩
    have lt := h.decreases edge
    have bound : rank modules m < modules.length := by
      simpa only [rank, List.length_map] using (List.idxOf_lt_length_iff.mpr
        (List.mem_map_of_mem (f := Module.name) hm))
    apply Reachable.step _ edge
    apply ih caller _ member
    change modules.length - rank modules caller < modules.length - rank modules m
    omega

theorem Linked.closed (h : Linked modules entry) :
    Reachable modules entry m ↔ m ∈ modules := ⟨Reachable.member, h.reachable⟩

theorem Linked.closure (h : Linked modules entry) (main : m ∈ modules) (key : m.name = entry) :
    d ∈ modules ↔ d = m ∨ Relation.TransGen (Edge modules) m d := by
  constructor
  · intro hd
    induction h.reachable hd with
    | root member name => exact .inl (h.unique member main (name.trans key.symm))
    | step _ edge ih =>
      right
      rcases ih edge.1 with rfl | prev
      · exact .single edge
      · exact .tail prev edge
  · rintro (rfl | path)
    · exact main
    · cases path with
      | single edge | tail _ edge => exact edge.2.1

theorem Linked.visible (h : Linked modules entry) (hm : m ∈ modules) (hd : d ∈ modules)
    (used : Imported m d n) : n ∈ d.exports ∧ rank modules d < rank modules m := by
  obtain ⟨i, hi, file, name⟩ := used
  obtain ⟨_, _, _, visible, unique⟩ := h.resolve hm hi name
  exact ⟨(unique d hd file.symm).symm ▸ visible, h.decreases ⟨hm, hd, i, hi, file⟩⟩

end Source.Project
