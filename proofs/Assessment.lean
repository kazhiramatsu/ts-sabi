import SourceTyping

/- A refuted file can contain valid helpers. Retain an independently checked
   finding for each task, with an explicit open status when proof search is
   inconclusive. Neither a passing sample nor a failed tactic proves a law. -/
namespace Source
open Coverage

inductive Status where
  | proved | refuted | unknown
  deriving DecidableEq

structure Finding where
  task : Task
  status : Status
  deriving DecidableEq

def Finding.Sound (text : List Nat) (ds : List Decl) (r : Finding) : Prop :=
  match r.status with
  | .proved => Law text ds r.task ∧ ResultLaw text ds r.task
  | .refuted => ¬ Law text ds r.task
  | .unknown => True

def Findings (text : List Nat) (ds : List Decl) : List Finding → Prop
  | [] => True
  | r :: rs => r.Sound text ds ∧ Findings text ds rs

def Assessed (text : List Nat) (rs : List Finding) : Prop :=
  ∃ ds, declarationsOf text = some ds ∧ Covered ds (tasks ds) ∧
    tasks ds = rs.map Finding.task ∧ Findings text ds rs

variable {text : List Nat} {ds : List Decl} {rs : List Finding}

theorem findings_iff : Findings text ds rs ↔ ∀ r ∈ rs, r.Sound text ds := by
  induction rs with
  | nil => simp [Findings]
  | cons _ _ ih => simp [Findings, ih]

theorem Finding.known {r : Finding} (sound : r.Sound text ds) (known : r.status ≠ .unknown) :
    r.status = .proved ↔ Law text ds r.task := by
  cases h : r.status <;> simp_all [Sound]

theorem Finding.unique {a b : Finding} {i : Nat}
    (distinct : ((rs.map Finding.task).flatMap slots).Nodup)
    (ma : a ∈ rs) (mb : b ∈ rs) (sa : i ∈ slots a.task) (sb : i ∈ slots b.task) : a = b := by
  induction rs with
  | nil => simp at ma
  | cons r rs ih =>
    simp only [List.map_cons, List.flatMap_cons, List.nodup_append] at distinct
    rcases List.mem_cons.mp ma with rfl | ha <;> rcases List.mem_cons.mp mb with rfl | hb
    · rfl
    · exact (distinct.2.2 _ sa _ (List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem hb, sb⟩) rfl).elim
    · exact (distinct.2.2 _ sb _ (List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem ha, sa⟩) rfl).elim
    · exact ih distinct.2.1 ha hb

theorem Assessed.each (checked : Assessed text rs) (read : declarationsOf text = some ds)
    {d : Decl} (hd : d ∈ ds) :
    ∃ r ∈ rs, d.id ∈ slots r.task ∧ Linked ds r.task ∧ r.Sound text ds ∧
      ∀ other ∈ rs, d.id ∈ slots other.task → other = r := by
  obtain ⟨_, parsed, cover, paired, laws⟩ := checked
  rw [read] at parsed
  cases parsed
  rw [paired] at cover
  obtain ⟨t, ht, hs⟩ := List.mem_flatMap.mp ((exact_ids cover d.id).mpr ⟨d, hd, rfl⟩)
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
  obtain ⟨_, _, _, distinct, _, links⟩ := cover
  exact ⟨r, hr, hs, links _ ht, findings_iff.mp laws _ hr,
    fun _ hm slot => Finding.unique distinct hm hr slot hs⟩

theorem Assessed.refutes (checked : Assessed text rs) {r : Finding} (hr : r ∈ rs)
    (failed : r.status = .refuted) : ¬ ProgramCorrect text := by
  obtain ⟨ds, read, _, paired, laws⟩ := checked
  rintro ⟨_, parsed, _, verified⟩
  rw [read] at parsed
  cases parsed
  have h := findings_iff.mp laws r hr
  rw [Finding.Sound, failed] at h
  exact h (verified r.task (by rw [paired]; exact List.mem_map_of_mem hr))

theorem Assessed.proves (checked : Assessed text rs) (all : ∀ r ∈ rs, r.status = .proved) :
    TypedProgram text := by
  obtain ⟨ds, read, cover, paired, laws⟩ := checked
  have each : ∀ t ∈ tasks ds, Law text ds t ∧ ResultLaw text ds t := by
    intro t ht
    rw [paired] at ht
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
    have h := findings_iff.mp laws _ hr
    rw [Finding.Sound, all r hr] at h
    exact h
  exact typed_program ⟨ds, read, cover, fun t h => (each t h).1⟩ read
    (result_laws_iff.mpr (fun t h => (each t h).2))

theorem Assessed.decided (checked : Assessed text rs)
    (closed : ∀ r ∈ rs, r.status ≠ .unknown) :
    ProgramCorrect text ↔ ∀ r ∈ rs, r.status = .proved := by
  constructor
  · intro valid r hr
    cases h : r.status with
    | proved => rfl
    | refuted => exact (checked.refutes hr h valid).elim
    | unknown => exact (closed r hr h).elim
  · exact fun all => (checked.proves all).1

end Source
