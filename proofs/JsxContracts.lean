import JsxContractRead

/- The two symbolic affine laws below justify checking an intercept
   and a slope. Failed checks preserve the exact argument, return value
   and right side of the parsed postcondition for both executions. -/
namespace ECMA.JSX.Contracts

structure Witness where
  name : Ident
  inputs : List Int
  returned : Int
  wanted : Int
  deriving DecidableEq, Repr

def Task.observation (q : Task) (f : File) (x : Int) : Witness :=
  ⟨q.name, [x], q.answer f x, q.wanted x⟩

def Task.failure (q : Task) (f : File) : Option Witness :=
  if q.answer f 0 = q.wanted 0 then
    if q.answer f 1 = q.wanted 1 then none
    else some (q.observation f 1)
  else some (q.observation f 0)

def File.verdicts (f : File) := f.tasks.map fun q => q.failure f

private theorem readProperty (e : Formula) : Objects.Locals.Affine (fun x => e.eval 0 x) :=
  e.affine (f := fun _ => 0) (g := fun t => t) (fun _ => by simp) (fun _ => by simp)

private theorem readInput (e : Formula) : Objects.Locals.Affine (fun x => e.eval x 0) :=
  e.affine (f := fun t => t) (g := fun _ => 0) (fun _ => by simp) (fun _ => by simp)

theorem Task.answerAffine (q : Task) (f : File) : Objects.Locals.Affine (fun x => q.answer f x) := by
  cases q with
  | component c => exact readProperty c.fn.body
  | renderer => exact readInput f.lowered.renderer.root.formula

theorem Task.wantedAffine (q : Task) : Objects.Locals.Affine (fun x => q.wanted x) := by
  cases q with
  | component c => exact readProperty c.expected
  | renderer _ expected => exact readInput expected

variable {ts js : List Nat} {f : File} {w : Witness} {i : Nat}

theorem Task.proves (q : Task) (ok : q.failure f = none) (x : Int) :
    q.answer f x = q.wanted x := by
  unfold failure at ok
  split at ok
  · rename_i atZero
    split at ok
    · rename_i atOne
      exact (q.answerAffine f x).trans (by
        dsimp only
        rw [atZero, atOne]
        exact (q.wantedAffine x).symm)
    contradiction
  contradiction

theorem Task.fails (q : Task) (bad : q.failure f = some w) :
    ∃ x, w = q.observation f x ∧ q.answer f x ≠ q.wanted x := by
  unfold failure at bad
  split at bad
  · split at bad
    · contradiction
    exact ⟨1, (Option.some.inj bad).symm, by assumption⟩
  exact ⟨0, (Option.some.inj bad).symm, by assumption⟩

def Task.Satisfies (q : Task) (ts js : List Nat) (i : Nat) :=
  ∀ x, Executed ts js i x (q.wanted x)

def ProgramCorrect (ts js : List Nat) :=
  ∃ f, Corresponds ts js f ∧ ∀ (i : Nat) (q : Task), f.tasks[i]? = some q → q.Satisfies ts js i

def CorrectAt (ts js : List Nat) (f : File) (i : Nat) :=
  Corresponds ts js f ∧ ∃ q, f.tasks[i]? = some q ∧
    f.names[i]? = some q.name ∧ q.Satisfies ts js i

def CounterexampleAt (ts js : List Nat) (f : File) (i : Nat) (w : Witness) :=
  Corresponds ts js f ∧ ∃ q x, f.tasks[i]? = some q ∧ f.names[i]? = some w.name ∧
    w = q.observation f x ∧ Executed ts js i x w.returned ∧ w.returned ≠ w.wanted

private theorem Corresponds.checked (h : Corresponds ts js f) {q : Task}
    (at_i : f.tasks[i]? = some q) (ok : q.failure f = none) : q.Satisfies ts js i := by
  intro x
  rw [← q.proves ok x]
  exact h.executedAt at_i x

theorem Corresponds.correctAt (h : Corresponds ts js f)
    (ok : f.verdicts[i]? = some none) : CorrectAt ts js f i := by
  rw [File.verdicts, List.getElem?_map] at ok
  obtain ⟨q,at_i,proved⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨h,q,at_i,by simp [Module.names,at_i],h.checked at_i proved⟩

theorem Corresponds.exposesAt (h : Corresponds ts js f)
    (bad : f.verdicts[i]? = some (some w)) : CounterexampleAt ts js f i w := by
  rw [File.verdicts, List.getElem?_map] at bad
  obtain ⟨q,at_i,failed⟩ := Option.map_eq_some_iff.mp bad
  obtain ⟨x,rfl,wrong⟩ := q.fails failed
  exact ⟨h,q,x,at_i,by simp [Module.names,at_i,Task.observation],rfl,h.executedAt at_i x,wrong⟩

theorem Corresponds.refutedAt (h : Corresponds ts js f)
    (bad : f.verdicts[i]? = some (some w)) : ¬ CorrectAt ts js f i := by
  obtain ⟨_,q,x,at_i,_,rfl,run,wrong⟩ := h.exposesAt bad
  rintro ⟨_,q',other,_,ok⟩
  obtain rfl := Option.some.inj (at_i.symm.trans other)
  exact wrong (run.unique (ok x))

theorem Corresponds.refutedProgram (h : Corresponds ts js f)
    (bad : f.verdicts[i]? = some (some w)) : ¬ ProgramCorrect ts js := by
  rintro ⟨g,other,ok⟩
  obtain rfl := Option.some.inj ((readPair_iff.mpr h).symm.trans (readPair_iff.mpr other))
  obtain ⟨_,q,x,at_i,_,rfl,run,wrong⟩ := h.exposesAt bad
  exact wrong (run.unique (ok i q at_i x))

private theorem allChecked (ok : f.verdicts.all Option.isNone = true)
    {q : Task} (mem : q ∈ f.tasks) : q.failure f = none :=
  Option.isNone_iff_eq_none.mp (List.all_eq_true.mp ok _ (List.mem_map_of_mem mem))

theorem Corresponds.allProved (h : Corresponds ts js f)
    (ok : f.verdicts.all Option.isNone = true) : ProgramCorrect ts js :=
  ⟨f,h,fun _ _ at_i => h.checked at_i (allChecked ok (List.mem_of_getElem? at_i))⟩

theorem program_iff (parsed : readPair ts js = some f) :
    f.verdicts.all Option.isNone = true ↔ ProgramCorrect ts js := by
  have h := readPair_iff.mp parsed
  refine ⟨h.allProved,?_⟩
  intro program
  apply List.all_eq_true.mpr
  rintro (_|w) mem
  · rfl
  obtain ⟨j,at_j⟩ := List.mem_iff_getElem?.mp mem
  exact False.elim (h.refutedProgram at_j program)

private theorem Corresponds.observed (h : Corresponds ts js f)
    (ok : f.verdicts.all Option.isNone = true) {arg result : Int} {fn : Component}
    {events : List Step} (issued : Issued f.renderer.components events)
    (called : Step.component fn arg result ∈ events) :
    ∃ c ∈ f.privateChecks, c.fn = fn ∧ result = c.expected.eval 0 arg := by
  have coverage := h.2.2.1
  have ⟨mem,run⟩ : fn ∈ f.renderer.components ∧ result = fn.invoke arg := issued _ called
  rw [← coverage] at mem
  obtain ⟨c,decl,rfl⟩ := List.mem_map.mp mem
  have listed : Task.component c ∈ f.tasks :=
    List.mem_append_left _ (List.mem_map_of_mem decl)
  exact ⟨c,decl,rfl,run.trans ((Task.component c).proves (allChecked ok listed) arg)⟩

-- In particular each component call in the actual rendering trace
-- satisfies the separately checked postcondition on its *own* argument.
theorem Corresponds.dispatch (h : Corresponds ts js f)
    (ok : f.verdicts.all Option.isNone = true) {x arg result : Int} {fn : Component}
    (called : Step.component fn arg result ∈ f.renderer.events attributes x) :
    ∃ c ∈ f.privateChecks, c.fn = fn ∧ result = c.expected.eval 0 arg := by
  have bound := h.2.2.2.2.2.1
  exact h.observed ok (JSX.File.issued f.renderer x h.scoped bound) called

-- Dispatch originating at a private entry must also match its contract
-- even if that entry is unreachable from the exported renderer.
theorem Corresponds.directDispatch (h : Corresponds ts js f)
    (ok : f.verdicts.all Option.isNone = true) {entry : Component} (mem : entry ∈ f.renderer.components)
    {x arg result : Int} {fn : Component}
    (called : Step.component fn arg result ∈ f.renderer.componentEvents attributes entry x) :
    ∃ c ∈ f.privateChecks, c.fn = fn ∧ result = c.expected.eval 0 arg := by
  have root : Issued f.renderer.components [.component entry x (entry.invoke x)] := by
    intro e here
    rw [List.mem_singleton.mp here]
    exact ⟨mem,rfl⟩
  exact h.observed ok (root.expand (List.Subset.refl _) h.scoped) called

theorem Corresponds.dispatchJS (h : Corresponds ts js f)
    (ok : f.verdicts.all Option.isNone = true) {x arg result : Int} {fn : Component}
    (called : Step.component fn arg result ∈ f.lowered.renderer.events properties x) :
    ∃ c ∈ f.privateChecks, c.fn = fn ∧ result = c.expected.eval 0 arg := by
  apply h.dispatch ok (x := x)
  rw [JSX.File.order]
  exact called

theorem Corresponds.rendered (h : Corresponds ts js f)
    (ok : f.verdicts.all Option.isNone = true) (x : Int) :
    JSX.File.holds f.renderer (JSX.File.observe f.renderer x) = true := by
  let q := Task.renderer f.renderer.name f.expected
  have listed : q ∈ f.tasks := List.mem_append_right _ (List.mem_singleton_self q)
  exact (h.assertion x _).mpr (q.proves (allChecked ok listed) x)

end ECMA.JSX.Contracts
