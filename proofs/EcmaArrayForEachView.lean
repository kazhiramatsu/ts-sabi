import EcmaArrayForEach

/- The callback checks indices and presence but never branches on an
   element's value. For one requested key we therefore track all presence
   flags and only the requested payload. No sample bound on length or
   bigint magnitude is used. -/
namespace ECMA.Arrays.Sparse.ForEach

abbrev View := Key → Observation

theorem View.at_if (p : Prop) [Decidable p] (a b : View) (k : Key) :
    (if p then a else b) k = if p then a k else b k := by split <;> rfl

def update (v : Int) (view : View) (edits : List Edit) : View :=
  fun k => observe v k (view k) edits

def applyEvents (bound : Nat) (v : Int) (view : View) : List Event → View
  | [] => view
  | e :: rest =>
    if e.index.val < bound then
      let next := if (view (.nat e.index.val)).has then update v view e.edits else view
      applyEvents bound v next rest
    else view

def projected (v : Int) (view : View) (before : List Edit) (events : List Event) : View :=
  let prior := update v view before
  applyEvents (prior (.nat 0)).length v prior events

structure Models (s : State) (view : View) : Prop where
  ordinary : Ordinary s
  all : ∀ k, Represents s k (view k)

variable {s : State} {a b : View} {k : Key}

theorem original_models {xs : List Int} (valid : xs.length < NativeArray.limit) :
    Models (copy xs) (original xs) := ⟨copy_ordinary valid, copy_original xs⟩

theorem Models.update_all (ok : Models s a) (v : Int) (edits : List Edit) :
    ∃ t, Sparse.execute v s edits = done t ∧ Models t (update v a edits) := by
  obtain ⟨t, ran, ordinary, _⟩ := execution edits v ok.ordinary (ok.all (.nat 0))
  refine ⟨t, ran, ordinary, ?_⟩
  intro j
  obtain ⟨u, same, _, observation⟩ := execution edits v ok.ordinary (ok.all j)
  have eq : t = u := congrArg Completion.state (ran.symm.trans same)
  exact eq.symm ▸ observation

theorem Models.step (ok : Models s a) (v : Int) (e : Event) :
    ∃ t, ForEach.step v s e.index.val e.edits = done t ∧
      Models t (if (a (.nat e.index.val)).has then update v a e.edits else a) := by
  rw [ForEach.step, (ok.all _).2.1]
  split
  · exact ok.update_all v e.edits
  · exact ⟨s, rfl, ok⟩

theorem Models.compact (ok : Models s a) (bound : Nat) (v : Int) (events : List Event) :
    ∃ t, ForEach.compact bound v s events = done t ∧ Models t (applyEvents bound v a events) := by
  induction events generalizing a s with
  | nil => exact ⟨s, rfl, ok⟩
  | cons e rest ih =>
    rw [ForEach.compact, applyEvents]
    split
    · obtain ⟨t, ran, next⟩ := ok.step v e
      rw [ran]
      exact ih next
    · exact ⟨s, rfl, ok⟩

structure Equivalent (k : Key) (a b : View) : Prop where
  lengths : ∀ i, (a i).length = (b i).length
  presence : ∀ i, (a i).has = (b i).has
  exact : a k = b k

theorem initial_equivalent (xs : List Int) (k : Key) :
    Equivalent k (original xs) (fun i => initial xs.length i (element xs k)) := by
  refine ⟨fun _ => rfl, ?_, (initial_eq xs k).symm⟩
  intro i
  rw [← initial_eq]
  simp only [initial, Observation.has]
  split <;> rfl

theorem Equivalent.edit (ok : Equivalent k a b) (v : Int) (cmd : Edit) :
    Equivalent k (fun j => cmd.observe v j (a j)) (fun j => cmd.observe v j (b j)) := by
  refine ⟨?_, ?_, congrArg (cmd.observe v k) ok.exact⟩
  · intro j
    cases cmd <;> simp only [Edit.observe, ok.lengths]
  · intro j
    cases cmd <;> simp only [Edit.observe, Observation.has] <;> split <;>
      first | rfl | exact ok.presence j

theorem Equivalent.updated (ok : Equivalent k a b) (v : Int) (edits : List Edit) :
    Equivalent k (update v a edits) (update v b edits) := by
  induction edits generalizing a b with
  | nil => exact ok
  | cons cmd rest ih => exact ih (ok.edit v cmd)

theorem Equivalent.events (ok : Equivalent k a b) (bound : Nat) (v : Int)
    (events : List Event) : Equivalent k (applyEvents bound v a events) (applyEvents bound v b events) := by
  induction events generalizing a b with
  | nil => exact ok
  | cons e rest ih =>
    rw [applyEvents, applyEvents]
    split
    · simp only [ok.presence]
      apply ih
      split
      · exact ok.updated v e.edits
      · exact ok
    · exact ok

theorem Equivalent.project (ok : Equivalent k a b) (v : Int) (before : List Edit)
    (events : List Event) : projected v a before events k = projected v b before events k := by
  have prior := ok.updated v before
  simp only [projected, prior.lengths]
  exact (prior.events _ _ _).exact

end ECMA.Arrays.Sparse.ForEach
