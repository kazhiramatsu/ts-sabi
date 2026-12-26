import Assessment
import TotalSpecification

/- An ambiguous or partial postcondition does not erase the other
   declarations' guarantees. A report covers exactly the original
   declarations, even if the whole-file goal has been refuted. -/
namespace Source
open Coverage Scalar

inductive SpecGoal where
  | unique | total
  deriving DecidableEq

def SpecGoal.law (g : SpecGoal) (text : List Nat) (ds : List Decl) : Task → Prop :=
  match g with
  | .unique => UniqueLaw text ds
  | .total => TotalLaw text ds

def SpecGoal.holds (g : SpecGoal) (text : List Nat) : Prop :=
  match g with
  | .unique => UniquelySpecified text
  | .total => TotalSpecifications text

def SpecGoal.finding (g : SpecGoal) (text : List Nat) (ds : List Decl) (r : Finding) : Prop :=
  match r.status with
  | .proved => g.law text ds r.task
  | .refuted => ¬ g.law text ds r.task
  | .unknown => True

def SpecGoal.findings (g : SpecGoal) (text : List Nat) (ds : List Decl) : List Finding → Prop
  | [] => True
  | r :: rs => g.finding text ds r ∧ g.findings text ds rs

def SpecAudit (g : SpecGoal) (text : List Nat) (rs : List Finding) : Prop :=
  TypedProgram text ∧ ∃ ds, declarationsOf text = some ds ∧
    tasks ds = rs.map Finding.task ∧ g.findings text ds rs

variable {g : SpecGoal} {text : List Nat} {ds : List Decl} {r : Finding}
    {rs : List Finding} {i j : Nat}

theorem SpecGoal.holds_iff (typed : TypedProgram text) (read : declarationsOf text = some ds) :
    g.holds text ↔ ∀ t ∈ tasks ds, g.law text ds t := by
  cases g with
  | unique =>
    exact ⟨fun h => unique_laws_iff.mp (h.2 ds read),
      fun h => uniquely_specified typed read (unique_laws_iff.mpr h)⟩
  | total =>
    exact ⟨fun h => total_laws_iff.mp (h.2 ds read),
      fun h => total_specifications typed read (total_laws_iff.mpr h)⟩

theorem SpecGoal.findings_iff :
    g.findings text ds rs ↔ ∀ r ∈ rs, g.finding text ds r := by
  induction rs with
  | nil => simp [findings]
  | cons r rs ih => simp [findings, ih]

theorem SpecAudit.matches_source (h : SpecAudit g text rs)
    (read : declarationsOf text = some ds) :
    tasks ds = rs.map Finding.task ∧ ∀ r ∈ rs, g.finding text ds r := by
  obtain ⟨_, _, same, aligned, evidence⟩ := h
  rw [read] at same
  cases same
  exact ⟨aligned, SpecGoal.findings_iff.mp evidence⟩

theorem SpecAudit.each (h : SpecAudit g text rs) (read : declarationsOf text = some ds)
    {d : Decl} (hd : d ∈ ds) :
    ∃ r ∈ rs, d.id ∈ slots r.task ∧ Linked ds r.task ∧ g.finding text ds r ∧
      ∀ other ∈ rs, d.id ∈ slots other.task → other = r := by
  obtain ⟨_, same, covered, _⟩ := h.1.1
  rw [read] at same
  cases same
  obtain ⟨aligned, laws⟩ := h.matches_source read
  rw [aligned] at covered
  obtain ⟨t, ht, slot⟩ := List.mem_flatMap.mp ((exact_ids covered d.id).mpr ⟨_, hd, rfl⟩)
  obtain ⟨f, member, rfl⟩ := List.mem_map.mp ht
  obtain ⟨_, _, _, distinct, _, linked⟩ := covered
  exact ⟨_, member, slot, linked _ ht, laws _ member,
    fun _ hm hs => Finding.unique distinct hm member hs slot⟩

theorem SpecAudit.known (h : SpecAudit g text rs) (read : declarationsOf text = some ds)
    (member : r ∈ rs) (known : r.status ≠ .unknown) :
    r.status = .proved ↔ g.law text ds r.task := by
  have evidence := (h.matches_source read).2 _ member
  cases e : r.status <;> simp_all [SpecGoal.finding]

theorem SpecAudit.refutes (h : SpecAudit g text rs) {task : Task}
    (member : (⟨task, .refuted⟩ : Finding) ∈ rs) : ¬ g.holds text := by
  obtain ⟨typed, ds, read, aligned, evidence⟩ := h
  intro all
  have ht : task ∈ tasks ds := aligned.symm ▸ List.mem_map_of_mem member
  have neg : ¬ g.law text ds task := SpecGoal.findings_iff.mp evidence _ member
  exact neg ((SpecGoal.holds_iff typed read).mp all task ht)

theorem SpecAudit.proves (h : SpecAudit g text rs)
    (all : ∀ r ∈ rs, r.status = .proved) : g.holds text := by
  obtain ⟨typed, ds, read, aligned, evidence⟩ := h
  apply (SpecGoal.holds_iff typed read).mpr
  rw [aligned]
  intro t ht
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
  have law := SpecGoal.findings_iff.mp evidence _ hr
  rwa [SpecGoal.finding, all _ hr] at law

theorem SpecAudit.decided (h : SpecAudit g text rs)
    (all : ∀ r ∈ rs, r.status ≠ .unknown) :
    g.holds text ↔ ∀ r ∈ rs, r.status = .proved := by
  refine ⟨?_, h.proves⟩
  intro verified r member
  obtain ⟨ds, read, aligned, _⟩ := h.2
  apply (h.known read member (all r member)).mpr
  apply (SpecGoal.holds_iff h.1 read).mp verified
  rw [aligned]
  exact List.mem_map_of_mem member

theorem SpecAudit.exact_result (h : SpecAudit .unique text rs)
    (read : declarationsOf text = some ds) (entry : (⟨.pair i j, .proved⟩ : Finding) ∈ rs) :
    ExactResult text ds i j := by
  obtain ⟨aligned, laws⟩ := h.matches_source read
  have member : Task.pair i j ∈ tasks ds := by rw [aligned]; exact List.mem_map_of_mem entry
  exact (exact_iff (h.1.results read member)).mpr (laws _ entry)

theorem SpecAudit.total_post (h : SpecAudit .total text rs)
    (read : declarationsOf text = some ds) (entry : (⟨.pair i j, .proved⟩ : Finding) ∈ rs) :
    TotalPost text ds j := (h.matches_source read).2 _ entry

theorem SpecAudit.decision {ss : List Finding} {ps : List Kind} {k : Kind} {args : List Datum}
    (unique : SpecAudit .unique text rs) (total : SpecAudit .total text ss)
    (read : declarationsOf text = some ds)
    (one : (⟨.pair i j, .proved⟩ : Finding) ∈ rs)
    (safe : (⟨.pair i j, .proved⟩ : Finding) ∈ ss)
    (body : signatureOf text ds i = some (ps, k)) (valid : Inputs ps args) :
    ∃ v, Inputs [k] [v] ∧ Returns text ds i j args v ∧
      ∀ w, Inputs [k] [w] → ∀ b,
        (invoke text ds j (args ++ [w]) = some (.ok (.bool b)) ↔ (b = true ↔ v = w)) := by
  have member : Task.pair i j ∈ tasks ds := by
    rw [(unique.matches_source read).1]
    exact List.mem_map_of_mem one
  obtain ⟨_, _, found, post, _⟩ := unique.1.results read member
  rw [body] at found
  cases found
  exact exact_boolean (unique.exact_result read one) (total.total_post read safe) body post valid

end Source
