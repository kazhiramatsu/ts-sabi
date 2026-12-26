import EffectStep

/- Stateful specifications are ordinary, read-only boolean functions.
   A normal check receives arguments, the old global values, the answer
   and the new globals, in declaration order. A RangeError check omits
   the answer. In its absence every admitted call must return normally. -/
namespace ECMA.Effect
open Primitive

structure Task where
  fn : Decl
  post : Decl
  onError : Option Decl

def Task.parts (t : Task) := t.fn :: t.post :: t.onError.toList

def Script.link (m : Script) (f : Decl) : Option Task := do
  _root_.guard (!specName f.name)
  let post ← m.decls.find? fun d => d.name == f.name ++ ensures
  let fail := m.decls.find? fun d => d.name == f.name ++ throws
  return ⟨f, post, fail⟩

def Script.tasks (m : Script) := m.decls.filterMap m.link

def Task.Valid (names : List Ident) (t : Task) : Prop :=
  specName t.fn.name = false ∧
    t.post.name = t.fn.name ++ ensures ∧ t.post.body.writes = [] ∧
    t.post.params.length = t.fn.params.length + names.length + 1 + names.length ∧
    ∀ d ∈ t.onError.toList, d.name = t.fn.name ++ throws ∧ d.body.writes = [] ∧
      d.params.length = t.fn.params.length + names.length + names.length

instance (ns : List Ident) (t : Task) : Decidable (Task.Valid ns t) := by
  unfold Task.Valid
  infer_instance

def Script.slots (m : Script) := m.tasks.flatMap fun t => t.parts.map Decl.name

-- Every procedure is required, including non-exported implementations,
-- normal checks and optional error checks. A missing local pair, an orphan
-- specification or a second use of the same declaration fails coverage.
def Covered (m : Script) : Prop :=
  m.decls.isEmpty = false ∧ (m.names ++ m.decls.map Decl.name).Nodup ∧
    m.slots.Nodup ∧ (∀ d ∈ m.decls, d.name ∈ m.slots) ∧
    ∀ t ∈ m.tasks, Task.Valid m.names t

instance (m : Script) : Decidable (Covered m) := by
  unfold Covered
  infer_instance

variable {m : Script} {t : Task} {d : Decl} {s : Store} {args : List Int}
    {out : Finish} {names : List Ident}

theorem Script.member (ht : t ∈ m.tasks) (hd : d ∈ t.parts) : d ∈ m.decls := by
  obtain ⟨fn, source, parsed⟩ := List.mem_filterMap.mp ht
  simp only [link] at parsed
  obtain ⟨_, _, parsed⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨post, found, parsed⟩ := Option.bind_eq_some_iff.mp parsed
  cases parsed
  simp only [Task.parts, List.mem_cons, Option.mem_toList] at hd
  rcases hd with rfl | rfl | err
  · exact source
  · exact List.mem_of_find?_eq_some found
  · exact List.mem_of_find?_eq_some err

private theorem same_name {ds : List Decl} {a b : Decl} (unique : (ds.map Decl.name).Nodup)
    (left : a ∈ ds) (right : b ∈ ds) (eq : a.name = b.name) : a = b := by
  induction ds with
  | nil => cases left
  | cons d ds ih =>
    simp only [List.map_cons, List.nodup_cons] at unique
    rcases List.mem_cons.mp left with rfl | hl <;> rcases List.mem_cons.mp right with rfl | hr
    · rfl
    · exact False.elim (unique.1 (List.mem_map.mpr ⟨_, hr, eq.symm⟩))
    · exact False.elim (unique.1 (List.mem_map.mpr ⟨_, hl, eq⟩))
    · exact ih unique.2 hl hr

private theorem task_unique {ts : List Task} {a b : Task}
    (unique : (ts.flatMap fun u => u.parts.map Decl.name).Nodup)
    (left : a ∈ ts) (right : b ∈ ts) (x : d ∈ a.parts) (y : d ∈ b.parts) : a = b := by
  induction ts with
  | nil => cases left
  | cons t ts ih =>
    simp only [List.flatMap_cons, List.nodup_append] at unique
    rcases List.mem_cons.mp left with rfl | hl <;> rcases List.mem_cons.mp right with rfl | hr
    · rfl
    · exact False.elim (unique.2.2 _ (List.mem_map_of_mem x) _
        (List.mem_flatMap.mpr ⟨_, hr, List.mem_map_of_mem y⟩) rfl)
    · exact False.elim (unique.2.2 _ (List.mem_map_of_mem y) _
        (List.mem_flatMap.mpr ⟨_, hl, List.mem_map_of_mem x⟩) rfl)
    · exact ih unique.2.1 hl hr

theorem Covered.each (ok : Covered m) (source : d ∈ m.decls) :
    ∃ t ∈ m.tasks, d ∈ t.parts ∧ Task.Valid m.names t ∧
      ∀ u ∈ m.tasks, d ∈ u.parts → t = u := by
  obtain ⟨t, member, slot⟩ := List.mem_flatMap.mp (ok.2.2.2.1 d source)
  obtain ⟨f, hd, eq⟩ := List.mem_map.mp slot
  obtain rfl := same_name (List.nodup_append.mp ok.2.1).2.1 (Script.member member hd) source eq
  exact ⟨t, member, hd, ok.2.2.2.2 t member,
    fun _ other matchesSlot => task_unique ok.2.2.1 member other hd matchesSlot⟩

def fromSnapshot (names : List Ident) (values : List Int) : Store :=
  fun x => ((names.zip values).lookup x).getD 0

def bindParams (d : Decl) (xs : List Int) := parameters d.params (xs.map Value.big)

def Invoked (names : List Ident) (d : Decl) (s : Store) (xs : List Int) (out : Finish) :=
  Exec names (bindParams d xs) s d.body out

def invoke (names : List Ident) (d : Decl) (s : Store) (xs : List Int) :=
  execute names (bindParams d xs) s d.body

-- The check always sees the final state, including on a throw.
def request (names : List Ident) (t : Task) (s : Store) (xs : List Int) (out : Finish) :
    Option (Decl × List Int) :=
  let before := xs ++ snapshot names s
  let after := snapshot names out.store
  match out.result with
  | .ok (.big n) => some (t.post, before ++ [n] ++ after)
  | .error .rangeError => t.onError.map fun f => (f, before ++ after)
  | _ => none

def Accepted (names : List Ident) (t : Task) (s : Store) (xs : List Int) (out : Finish) : Prop :=
  ∃ f vs, request names t s xs out = some (f, vs) ∧
    ∃ check, Invoked names f out.store vs check ∧ check.result = .ok (.bool true)

def Meets (names : List Ident) (t : Task) (s : Store) (xs : List Int) : Prop :=
  ∃ out, Invoked names t.fn s xs out ∧ Accepted names t s xs out

def Law (names : List Ident) (t : Task) : Prop :=
  ∀ s xs, xs.length = t.fn.params.length → Meets names t s xs

def Correct (m : Script) := Covered m ∧ ∀ t ∈ m.tasks, Law m.names t

theorem Correct.each (ok : Correct m) (source : d ∈ m.decls) :
    ∃ t ∈ m.tasks, d ∈ t.parts ∧ Task.Valid m.names t ∧ Law m.names t ∧
      ∀ u ∈ m.tasks, d ∈ u.parts → t = u := by
  obtain ⟨t, mem, slot, valid, only⟩ := ok.1.each source
  exact ⟨t, mem, slot, valid, ok.2 _ mem, only⟩

theorem Law.result (h : Law names t) (arity : args.length = t.fn.params.length)
    (ran : Invoked names t.fn s args out) : Accepted names t s args out := by
  obtain ⟨_, other, check⟩ := h s args arity
  exact Exec.unique other ran ▸ check

theorem Law.normal (h : Law names t) (ordinary : t.onError = none) (s : Store)
    (arity : args.length = t.fn.params.length) :
    ∃ out v, Invoked names t.fn s args out ∧ out.result = .ok (.big v) ∧
      Accepted names t s args out := by
  obtain ⟨o, hit, check⟩ := h s args arity
  have ⟨_, _, ask, _⟩ := check
  unfold request at ask
  split at ask
  · exact ⟨o, _, hit, by assumption, check⟩
  · simp [ordinary] at ask
  · contradiction

def passed : Completion → Bool
  | .ok (.bool b) => b
  | _ => false

-- none means the semantics does not define one of the operations. Such
-- a case is never a certificate of failure, nor a certificate of success.
def judge (names : List Ident) (t : Task) (s : Store) (xs : List Int) : Option Bool := do
  let out ← invoke names t.fn s xs
  match request names t s xs out with
  | none => some false
  | some (f, vs) => do
    let check ← invoke names f out.store vs
    some (passed check.result)

theorem passed_iff (c : Completion) : passed c = true ↔ c = .ok (.bool true) := by
  cases c with
  | error => simp [passed]
  | ok x => cases x <;> simp [passed]

theorem judge_iff {b : Bool} (h : judge names t s args = some b) :
    Meets names t s args ↔ b = true := by
  unfold judge at h
  obtain ⟨o, body, h⟩ := Option.bind_eq_some_iff.mp h
  have run : Invoked names t.fn s args o := execute_sound body
  have unique : Meets names t s args ↔ Accepted names t s args o := by
    constructor
    · rintro ⟨other, alt, ok⟩
      exact Exec.unique alt run ▸ ok
    · exact fun ok => ⟨o, run, ok⟩
  rw [unique, Accepted]
  cases ask : request names t s args o with
  | none => simp [ask] at h ⊢; exact h
  | some req =>
    obtain ⟨f, vs⟩ := req
    rw [ask] at h
    obtain ⟨check, response, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rw [passed_iff]
    constructor
    · rintro ⟨g, ys, same, other, read, ok⟩
      cases Option.some.inj same
      have eq := Exec.unique (execute_sound response) read
      exact eq.symm ▸ ok
    · exact fun ok => ⟨_, _, rfl, check, execute_sound response, ok⟩

def All : Nat → (List Int → Prop) → Prop
  | 0, p => p []
  | n + 1, p => ∀ x : Int, All n (fun vs => p (x :: vs))

theorem all_inputs (n : Nat) (p : List Int → Prop) (h : All n p) :
    ∀ xs, xs.length = n → p xs := by
  induction n generalizing p with
  | zero => intro xs len; rwa [List.length_eq_zero_iff.mp len]
  | succ n ih =>
    intro xs len
    cases xs with
    | nil => contradiction
    | cons x xs => exact ih _ (h x) xs (Nat.succ.inj len)

theorem verified (proof : ∀ s, All t.fn.params.length (fun xs => judge names t s xs = some true)) :
    Law names t :=
  fun s xs len => (judge_iff (all_inputs _ _ (proof s) xs len)).mpr rfl

theorem refuted (len : args.length = t.fn.params.length) (rejected : judge names t s args = some false) :
    ¬ Law names t := fun law => Bool.noConfusion ((judge_iff rejected).mp (law s args len))

end ECMA.Effect
