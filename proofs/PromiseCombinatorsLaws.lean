import PromiseCombinators
import PromiseLaws

namespace ECMA.Promises.Combinators
open Objects

section
variable {f : Frame} {i j : Nat} {out old : Outcome} {slots : List (Option Outcome)}

private theorem decode_list {read : α → Option β} {write : β → α}
    (inverse : ∀ x y, read x = some y ↔ x = write y) (xs : List α) (ys : List β) :
    xs.mapM read = some ys ↔ xs = ys.map write := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih =>
    cases ys <;> simp [Option.bind_eq_some_iff, inverse, ih]

-- These equivalences guarantee both the size and the order of the
-- returned values, snapshots and rejection reasons.
theorem all_values (vs : List Val) :
    collect slots .all = some (.values vs) ↔ slots = vs.map (fun v => some (.ok v)) := by
  simp [collect, Option.map_eq_some_iff]
  apply decode_list
  intro x v
  cases x with
  | none => simp [fulfilled]
  | some out => cases out <;> simp [fulfilled]

theorem all_snapshots (xs : List Outcome) :
    collect slots .allSettled = some (.snapshots xs) ↔ slots = xs.map some := by
  simp [collect, Option.map_eq_some_iff]
  exact decode_list (fun _ _ => Iff.rfl) _ _

theorem any_errors (es : List Abrupt) :
    collect slots .any = some (.aggregate es) ↔ slots = es.map (fun e => some (.error e)) := by
  simp [collect, Option.map_eq_some_iff]
  apply decode_list
  intro x e
  cases x with
  | none => simp [rejected]
  | some out => cases out <;> simp [rejected]

private theorem no_missing (read : Option Outcome → Option α) (empty : read none = none)
    (missing : slots[i]? = some none) : slots.mapM read = none := by
  induction slots generalizing i with
  | nil => simp at missing
  | cons x xs ih =>
    cases i with
    | zero =>
      simp at missing
      simp [missing, empty]
    | succ i =>
      simp at missing
      simp [ih missing]

theorem wait_for_every_slot (kind : Kind) (missing : slots[i]? = some none) :
    collect slots kind = none := by
  cases kind with
  | all => simp [collect, no_missing fulfilled rfl missing]
  | allSettled => simp [collect, no_missing id rfl missing]
  | any => simp [collect, no_missing rejected rfl missing]
  | race => rfl

theorem empty_results :
    collect [] .all = some (.values []) ∧ collect [] .allSettled = some (.snapshots []) ∧
    collect [] .any = some (.aggregate []) ∧ collect [] .race = none := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem initial_nonempty (kind : Kind) (n : Nat) :
    collect (List.replicate (n+1) none) kind = none :=
  wait_for_every_slot (i := 0) kind (by simp [List.replicate_succ])

theorem react_immediate (i : Nat) (now : immediate f.kind out) :
    f.react i out = (f, some (.single out)) := by simp [Frame.react, now]

theorem react_stores (store : immediate f.kind out = false) (free : f.slots[i]? = some none) :
    (f.react i out).1.slots[i]? = some (some out) := by
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp free
  simp [Frame.react, store, free, List.getElem?_set_self lt]

theorem react_duplicate (store : immediate f.kind out = false)
    (full : f.slots[i]? = some (some old)) : f.react i out = (f, none) := by
  simp [Frame.react, store, full]

theorem react_other (f : Frame) (out : Outcome) (diff : i ≠ j) :
    (f.react i out).1.slots[j]? = f.slots[j]? := by
  unfold Frame.react
  split
  · rfl
  · split <;> simp [List.getElem?_set_ne diff]

theorem react_keeps (j : Nat) (out : Outcome) (full : f.slots[i]? = some (some old)) :
    (f.react j out).1.slots[i]? = some (some old) := by
  by_cases same : j = i
  · subst j
    cases h : immediate f.kind out <;> simp [Frame.react, full, h]
  · exact (react_other f out same).trans full

def Frame.remaining (f : Frame) := f.slots.countP Option.isNone

theorem react_decrements (store : immediate f.kind out = false) (free : f.slots[i]? = some none) :
    (f.react i out).1.remaining = f.remaining - 1 := by
  obtain ⟨lt, value⟩ := List.getElem?_eq_some_iff.mp free
  simp [Frame.remaining, Frame.react, store, free, List.countP_set lt, value]

def Frame.after (f : Frame) : List (Nat × Outcome) → Frame
  | [] => f
  | (j, value) :: rest => (f.react j value).1.after rest

-- The first callback to store a value owns that slot through any later
-- trace, including calls to the opposite allSettled callback.
theorem after_keeps (later : List (Nat × Outcome)) (full : f.slots[i]? = some (some old)) :
    (f.after later).slots[i]? = some (some old) := by
  induction later generalizing f with
  | nil => exact full
  | cons event rest ih => exact ih (react_keeps event.1 event.2 full)

theorem first_slot_wins (store : immediate f.kind out = false)
    (free : f.slots[i]? = some none) (later : List (Nat × Outcome)) :
    (f.after ((i, out) :: later)).slots[i]? = some (some out) :=
  after_keeps later (react_stores store free)

theorem react_kind (f : Frame) (i : Nat) (out : Outcome) : (f.react i out).1.kind = f.kind := by
  unfold Frame.react
  split
  · rfl
  · split <;> rfl

theorem after_length (f : Frame) (events : List (Nat × Outcome)) :
    (f.after events).slots.length = f.slots.length := by
  induction events generalizing f with
  | nil => rfl
  | cons event rest ih =>
    rw [Frame.after, ih]
    unfold Frame.react
    split
    · rfl
    · split <;> simp

def firstStored (kind : Kind) (i : Nat) : List (Nat × Outcome) → Option Outcome
  | [] => none
  | (j, out) :: rest =>
    if i = j ∧ immediate kind out = false then some out else firstStored kind i rest

-- A declarative per-index specification for an arbitrary stream of
-- callbacks. Different indices may be interleaved and repeated.
theorem after_exact (events : List (Nat × Outcome)) (free : f.slots[i]? = some none) :
    (f.after events).slots[i]? = some (firstStored f.kind i events) := by
  induction events generalizing f with
  | nil => exact free
  | cons event rest ih =>
    obtain ⟨j, out⟩ := event
    rw [firstStored]
    by_cases same : j = i
    · subst j
      cases h : immediate f.kind out with
      | true => simpa [Frame.after, react_immediate i h] using ih free
      | false => simpa using first_slot_wins h free rest
    · rw [ite_eq_right (by simp [Ne.symm same]), Frame.after, ih ((react_other f out same).trans free),
        react_kind]

theorem after_ordered (events : List (Nat × Outcome)) (expected : List Outcome)
    (blank : f.slots = List.replicate expected.length none)
    (first : ∀ i out, expected[i]? = some out → firstStored f.kind i events = some out) :
    (f.after events).slots = expected.map some := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map]
  cases h : expected[i]? with
  | none =>
    have absent := List.getElem?_eq_none_iff.mp h
    apply List.getElem?_eq_none_iff.mpr
    simpa [after_length, blank] using absent
  | some out =>
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp h
    have free : f.slots[i]? = some none := by simp [blank, lt]
    rw [after_exact events free, first i out h]
    rfl

end

section
variable {host : Host} {f : Frame} {s t : State} {i : Nat} {out old : Outcome}
  {run next : Session} {a : Arena} {rest : Option Resume}

theorem publish_single (host : Host) (f : Frame) (s : State) (out : Outcome) :
    publish host f s (some (.single out)) = forward host f.pair out s := by
  by_cases locked : s.cells f.pair.cell = some (f.pair.promise, true)
  · simp [publish, locked]
    cases out <;> exact (claim_used _ locked).symm
  · simp [publish, locked, render]

theorem publish_locked (host : Host) (result : Option Delivery)
    (locked : s.cells f.pair.cell = some (f.pair.promise, true)) :
    publish host f s result = some s := by cases result <;> simp [publish, locked]

theorem notify_duplicate (host : Host) (store : immediate run.frame.kind out = false)
    (full : run.frame.slots[i]? = some (some old)) : notify host i out run = some run := by
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp full
  simp [notify, lt, _root_.guard, react_duplicate store full, publish]

-- These callbacks use the target pair directly. They need not wait for
-- other slots, even if those slots will remain pending indefinitely.
theorem notify_immediate (host : Host) (valid : i < run.frame.slots.length)
    (now : immediate run.frame.kind out) :
    notify host i out run = (forward host run.frame.pair out run.state).map
      (fun state => {run with state}) := by
  simp [notify, valid, _root_.guard, react_immediate i now, publish_single]
  cases forward host run.frame.pair out run.state <;> rfl

theorem all_rejects_early (host : Host) (e : Abrupt) (kind : run.frame.kind = .all)
    (valid : i < run.frame.slots.length) :
    notify host i (.error e) run = (reject run.frame.pair e run.state).map
      (fun state => {run with state}) :=
  notify_immediate host valid (by simp [kind, immediate])

theorem any_resolves_early (host : Host) (v : Val) (kind : run.frame.kind = .any)
    (valid : i < run.frame.slots.length) :
    notify host i (.ok v) run = (resolve host run.frame.pair v run.state).map
      (fun state => {run with state}) :=
  notify_immediate host valid (by simp [kind, immediate])

theorem race_first (host : Host) (out : Outcome) (kind : run.frame.kind = .race)
    (valid : i < run.frame.slots.length) :
    notify host i out run = (forward host run.frame.pair out run.state).map
      (fun state => {run with state}) :=
  notify_immediate host valid (by simp [kind, immediate])

-- Resolve can lock a still-pending target by making it follow a thenable.
-- A later race callback cannot displace that choice, even in that case.
theorem race_first_wins (kind : run.frame.kind = .race) (valid : i < run.frame.slots.length)
    (first : notify host i out run = some next) {j : Nat} (later : j < next.frame.slots.length)
    (again : Outcome) : notify host j again next = some next := by
  rw [race_first host out kind valid, Option.map_eq_some_iff] at first
  obtain ⟨s, done, rfl⟩ := first
  rw [race_first (run := {run with state := s}) host again kind later]
  simp [first_call_wins again done]

theorem empty_race (host : Host) {pair : Resolver} (made : create a.target s = some (pair, t)) :
    start host .race a [] s = some ⟨⟨.race, a, pair, []⟩, t⟩ := by
  simp [start, made, _root_.guard, install, collect, publish]

-- With at least one input the synchronous call only registers callbacks.
-- Resolution by an element function requires a subsequent job turn.
theorem nonempty_registration {kind : Kind} {v : Val} {vs : List Val} {pair : Resolver} {u : State}
    (size : (kind == .race || vs.length + 1 ≤ 4294967295) = true)
    (made : create a.target s = some (pair, t))
    (registered : install host a 0 (v :: vs) t = some u) :
    start host kind a (v :: vs) s = some
      ⟨⟨kind, a, pair, List.replicate (vs.length+1) none⟩, u⟩ := by
  simp only [start, size, _root_.guard, made, registered, List.length_cons, initial_nonempty,
    publish, ↓reduceIte, pure, bind, Option.bind]

theorem install_appends {inputs : List Val} (ran : install host a i inputs s = some t) :
    Appends s t := by
  induction inputs generalizing i s with
  | nil => cases ran; exact .refl _
  | cons _ _ ih =>
    rw [install] at ran
    obtain ⟨⟨_, _⟩, resolved, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_, registered, ran⟩ := Option.bind_eq_some_iff.mp ran
    exact (promiseResolve_appends resolved).trans ((register_appends registered).trans (ih ran))

theorem publish_appends {result : Option Delivery} (ran : publish host f s result = some t) :
    Appends s t := by
  cases result with
  | none => cases ran; exact .refl _
  | some result =>
    rw [publish] at ran
    split at ran
    · cases ran; exact .refl _
    obtain ⟨⟨_, _⟩, _, ran⟩ := Option.bind_eq_some_iff.mp ran
    have next := (forward_progress ran).1
    exact next

theorem start_appends {kind : Kind} {inputs : List Val}
    (ran : start host kind a inputs s = some run) : Appends s run.state := by
  unfold start at ran
  obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_, _⟩, made, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, installed, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, published, same⟩ := Option.bind_eq_some_iff.mp ran
  cases same
  exact (create_appends made).trans ((install_appends installed).trans (publish_appends published))

theorem notify_appends (ran : notify host i out run = some next) : Appends run.state next.state := by
  unfold notify at ran
  obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, published, same⟩ := Option.bind_eq_some_iff.mp ran
  cases same
  exact publish_appends published

theorem route_appends {before : Option Resume} (ran : route host run before = some (next, rest)) :
    Appends run.state next.state := by
  cases before with
  | none => cases ran; exact .refl _
  | some tag =>
    obtain ⟨tag, value⟩ := tag
    simp only [route] at ran
    split at ran
    · obtain ⟨_, notified, same⟩ := Option.bind_eq_some_iff.mp ran
      cases same
      exact notify_appends notified
    · cases ran; exact .refl _

theorem turn_trace (ran : turn host run = some (next, rest)) :
    ∃ job, QueueTrace host run.state [job] next.state := by
  obtain ⟨⟨s, received⟩, stepped, routed⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨job, _, head, _⟩ := step_fifo stepped
  exact ⟨job, .turn head stepped (.sync (route_appends routed) (.stop _))⟩

end
end ECMA.Promises.Combinators
