import SourceResults

/- A mixed file also gets an independent theorem for exactly the tasks
   the source interpreter can read. The list is recomputed from the text.
   A file with no such tasks cannot satisfy SubsetCorrect. -/
namespace Source
open Coverage

def supported (ids : List Nat) : Task → Bool
  | .guard _ => true
  | .pair i j => ids.contains i && ids.contains j

def interpretedTasks (text : List Nat) : Option (List Task) := do
  let ds ← declarationsOf text
  let fs ← Scalar.library text ds
  some ((tasks ds).filter (supported (Scalar.available fs ds)))

def SubsetCorrect (text : List Nat) : Prop :=
  ∃ ds ts, declarationsOf text = some ds ∧ Covered ds (tasks ds) ∧
    interpretedTasks text = some ts ∧ ts ≠ [] ∧ ∀ t ∈ ts, Law text ds t

variable {text : List Nat} {ds : List Decl} {fs : Scalar.Library}
    {ids : List Nat} {ts : List Task}

theorem interpreted_eq (read : declarationsOf text = some ds)
    (lib : Scalar.library text ds = some fs) (available : Scalar.available fs ds = ids) :
    interpretedTasks text = some ((tasks ds).filter (supported ids)) := by
  simp [interpretedTasks, read, lib, available]

theorem interpreted_mem (read : declarationsOf text = some ds)
    (lib : Scalar.library text ds = some fs) (available : Scalar.available fs ds = ids)
    (found : interpretedTasks text = some ts) (t : Task) :
    t ∈ ts ↔ t ∈ tasks ds ∧ supported ids t = true := by
  rw [interpreted_eq read lib available] at found
  cases found
  exact List.mem_filter

def Laws (text : List Nat) (ds : List Decl) : List Task → Prop
  | [] => True
  | t :: rest => Law text ds t ∧ Laws text ds rest

theorem laws_iff : Laws text ds ts ↔ ∀ t ∈ ts, Law text ds t := by
  induction ts with
  | nil => simp [Laws]
  | cons _ _ ih => simp [Laws, ih]

theorem subset_iff (read : declarationsOf text = some ds) (covered : Covered ds (tasks ds))
    (found : interpretedTasks text = some ts) (valid : ts ≠ []) :
    Laws text ds ts ↔ SubsetCorrect text := by
  constructor
  · exact fun h => ⟨ds, ts, read, covered, found, valid, laws_iff.mp h⟩
  · rintro ⟨_, _, decls, _, tasks, _, laws⟩
    rw [read] at decls
    rw [found] at tasks
    cases decls
    cases tasks
    exact laws_iff.mpr laws

theorem SubsetCorrect.total (correct : SubsetCorrect text)
    (read : declarationsOf text = some ds) (found : interpretedTasks text = some ts)
    {i j : Nat} (member : Task.pair i j ∈ ts) :
    Scalar.Total text ds i j := by
  obtain ⟨_, _, decls, _, tasks, _, laws⟩ := correct
  rw [read] at decls
  rw [found] at tasks
  cases decls
  cases tasks
  exact Scalar.total_iff.mp (laws _ member)

end Source
