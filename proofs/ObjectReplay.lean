import ObjectLaws

/- A replay law for ordinary property writes, deletion, prototype
   changes and callbacks. The input is the heap before the action.
   Call, key snapshot and descriptor inspection events are markers.
   Actual effects of a callback must appear separately. A define event
   here records a data write preserving attributes, not an arbitrary
   descriptor replacement. Actions that change attributes or private
   slots have no blanket replay guarantee. -/
namespace ECMA.Objects.Replay

def step (s : Heap) : Event → Option Heap
  | .define x k v => do
    let d ← dataDescriptor (s x) k v
    return put s x ((s x).define k d)
  | .delete x k => some (put s x ((s x).remove k))
  | .prototype x parent => some (put s x {s x with proto := parent})
  | .call _ _ _ | .keys _ _ | .inspect _ _ => some s
  | .privateAdd _ _ | .privateSet _ _ _ => none

def replay (s : Heap) : List Event → Option Heap
  | [] => some s
  | e :: rest => (step s e).bind fun t => replay t rest

variable {s t u : Heap} {xs ys : List Event}

theorem append (first : replay s xs = some t) :
    replay s (xs ++ ys) = replay t ys := by
  induction xs generalizing s with
  | nil => cases first; rfl
  | cons e rest ih =>
    obtain ⟨m, emitted, tail⟩ := Option.bind_eq_some_iff.mp first
    simp only [List.cons_append, replay, emitted, Option.bind_some]
    exact ih tail

theorem split_iff :
    replay s (xs ++ ys) = some t ↔ ∃ m, replay s xs = some m ∧ replay m ys = some t := by
  constructor
  · intro run
    induction xs generalizing s with
    | nil => exact ⟨s, rfl, run⟩
    | cons e rest ih =>
      obtain ⟨m, emitted, tail⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨n, before, after⟩ := ih tail
      exact ⟨n, Option.bind_eq_some_iff.mpr ⟨m, emitted, before⟩, after⟩
  · rintro ⟨m, first, second⟩
    rwa [append first]

def touches (addr : Ref) : Event → Bool
  | .define x _ _ | .delete x _ | .prototype x _ => addr == x
  | _ => false

def writes (addr : Ref) (k : Key) : Event → Bool
  | .define x j _ | .delete x j => addr == x && k == j
  | _ => false

theorem frame_step {e : Event} {addr : Ref}
    (ran : step s e = some t) (kept : touches addr e = false) : t addr = s addr := by
  cases e <;> simp [step, touches, Bool.beq_eq_decide_eq] at ran kept
  case define =>
    obtain ⟨d, _, value⟩ := Option.bind_eq_some_iff.mp ran
    cases value
    exact put_other _ _ kept
  all_goals subst t <;> first | rfl | exact put_other _ _ kept

theorem frame {addr : Ref} (ran : replay s xs = some t)
    (kept : ∀ e ∈ xs, touches addr e = false) : t addr = s addr := by
  induction xs generalizing s with
  | nil => cases ran; rfl
  | cons e rest ih =>
    obtain ⟨m, emitted, tail⟩ := Option.bind_eq_some_iff.mp ran
    exact (ih tail (fun a ha => kept a (List.mem_cons_of_mem _ ha))).trans
      (frame_step emitted (kept e (by simp)))

private theorem other_remove {k j : Key} (ne : j ≠ k) (xs : List (Key × Descriptor)) :
    (xs.filter (fun p => p.1 != k)).lookup j = xs.lookup j := by
  induction xs with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨x, d⟩ := pair
    by_cases h : x = k
    · subst x
      simp [List.lookup, ne, Bool.beq_eq_decide_eq, ih]
    · simp [List.lookup, h, Bool.beq_eq_decide_eq, ih]

theorem slot_step {e : Event} {addr : Ref} {k : Key}
    (ran : step s e = some t) (kept : writes addr k e = false) :
    (t addr).own k = (s addr).own k := by
  by_cases unchanged : touches addr e = false
  · rw [frame_step ran unchanged]
  cases e <;> simp [step, touches, writes, Bool.beq_eq_decide_eq] at ran kept unchanged
  case define =>
    obtain ⟨d, _, value⟩ := Option.bind_eq_some_iff.mp ran
    cases value
    subst addr
    rw [put_here]
    exact Obj.own_other _ (kept rfl)
  case delete =>
    subst addr t
    rw [put_here]
    exact other_remove (kept rfl) _
  case prototype =>
    subst addr t
    rw [put_here]
    rfl

theorem slot {addr : Ref} {k : Key} (ran : replay s xs = some t)
    (kept : ∀ e ∈ xs, writes addr k e = false) :
    (t addr).own k = (s addr).own k := by
  induction xs generalizing s with
  | nil => cases ran; rfl
  | cons e rest ih =>
    obtain ⟨m, emitted, tail⟩ := Option.bind_eq_some_iff.mp ran
    exact (ih tail (fun a ha => kept a (List.mem_cons_of_mem _ ha))).trans
      (slot_step emitted (kept e (by simp)))

-- Recorded talks about both normal and abrupt completions. An
-- unsupported execution carries no claim of successful replay.
def Recorded (action : Action α) :=
  ∀ s out, action s = some out → replay s out.events = some out.heap

theorem Recorded.bind {first : Action α} {next : α → Action β}
    (a : Recorded first) (b : ∀ v, Recorded (next v)) :
    Recorded (first >>= next) := by
  intro s out ran
  change bindAction first next s = some out at ran
  unfold bindAction at ran
  obtain ⟨r, h, step⟩ := Option.bind_eq_some_iff.mp ran
  have before := a s r h
  cases hres : r.result with
  | error e =>
    rw [hres] at step
    cases step
    exact before
  | ok v =>
    rw [hres] at step
    obtain ⟨after, done, eq⟩ := Option.bind_eq_some_iff.mp step
    cases eq
    exact split_iff.mpr ⟨r.heap, before, b v r.heap after done⟩

theorem returned (v : α) : Recorded (ret v) := by
  intro s out ran
  cases ran
  rfl

theorem thrown (e : Abrupt) : Recorded (abrupt (α := α) e) := by
  intro s out ran
  cases ran
  rfl

theorem missing : Recorded (unsupported (α := α)) := by
  intro s out ran
  cases ran

theorem inspect : Recorded current := by
  intro s out ran
  cases ran
  rfl

theorem marker (e : Event) (silent : ∀ s, step s e = some s) : Recorded (emit e) := by
  intro s out ran
  cases ran
  simp [replay, silent]

def RecordedHooks (h : Hooks) := ∀ fn self args, Recorded (h fn self args)

theorem call_logged {h : Hooks} (hooks : RecordedHooks h) (fn : Ref) (self : Val)
    (args : List Val) : Recorded (call h fn self args) :=
  (marker (.call fn self args) (fun _ => rfl)).bind fun _ => hooks fn self args

theorem get_logged {h : Hooks} (hooks : RecordedHooks h) (fuel : Nat) (x : Ref)
    (k : Key) (self : Val) : Recorded (ordinaryGet h fuel x k self) := by
  induction fuel generalizing x with
  | zero => exact missing
  | succ n ih =>
    rw [ordinaryGet]
    apply inspect.bind
    intro s
    split
    · split
      · exact returned _
      · exact ih _
    · split
      · exact returned _
      · exact returned _
      · exact call_logged hooks _ _ _

theorem data_logged (self : Val) (k : Key) (v : Val) :
    Recorded (writeData self k v) := by
  intro s out ran
  cases self with
  | prim => cases ran; rfl
  | ref x =>
    simp only [writeData, current_bind] at ran
    cases d : dataDescriptor (s x) k v with
    | none =>
      rw [d] at ran
      cases ran
      rfl
    | some desc =>
      rw [d] at ran
      cases ran
      simp [replay, step, d]

theorem set_logged {h : Hooks} (hooks : RecordedHooks h) (fuel : Nat) (x : Ref)
    (k : Key) (v self : Val) : Recorded (ordinarySet h fuel x k v self) := by
  induction fuel generalizing x with
  | zero => exact missing
  | succ n ih =>
    rw [ordinarySet]
    apply inspect.bind
    intro s
    split
    · split
      · exact data_logged _ _ _
      · exact ih _
    · split
      · exact returned _
      · exact data_logged _ _ _
      · exact returned _
      · apply (call_logged hooks _ _ _).bind
        exact fun _ => returned true

theorem require_logged {action : Action Bool} (ok : Recorded action) :
    Recorded (requireSet action) := by
  apply ok.bind
  intro flag
  cases flag
  · exact thrown _
  · exact returned ()

theorem delete_logged (x : Ref) (k : Key) : Recorded (ordinaryDelete x k) := by
  intro s out ran
  simp only [ordinaryDelete, current_bind] at ran
  cases found : (s x).own k with
  | none => rw [found] at ran; cases ran; rfl
  | some d =>
    cases cfg : d.configurable <;> simp only [found, cfg] at ran <;> cases ran <;> rfl

theorem parent_logged (fuel : Nat) (x : Ref) (parent : Option Ref) :
    Recorded (ordinarySetPrototypeOf fuel x parent) := by
  intro s out ran
  simp only [ordinarySetPrototypeOf, current_bind] at ran
  split at ran
  · cases ran
    rfl
  split at ran
  · cases ran
    rfl
  cases decision : safeParent s x fuel parent with
  | none => rw [decision] at ran; cases ran
  | some safe =>
    cases safe <;> rw [decision] at ran <;> cases ran <;> rfl

theorem object_parent_logged (fuel : Nat) (x : Ref) (parent : Option Ref) :
    Recorded (objectSetPrototypeOf fuel x parent) :=
  (require_logged (parent_logged fuel x parent)).bind fun _ => returned _

structure RecordedMethods (m : Methods) : Prop where
  keys : ∀ x, Recorded (m.keys x)
  own : ∀ x k, Recorded (m.own x k)
  get : ∀ x k self, Recorded (m.get x k self)
  set : ∀ x k v self, Recorded (m.set x k v self)

theorem methods {h : Hooks} (hooks : RecordedHooks h) (fuel : Nat) :
    RecordedMethods (ordinary h fuel) :=
  ⟨fun _ => inspect.bind (fun _ => returned _), fun _ _ => inspect.bind (fun _ => returned _),
    get_logged hooks fuel, set_logged hooks fuel⟩

variable {m : Methods}

theorem RecordedMethods.copy_key (ok : RecordedMethods m) (dst src : Ref) (k : Key) :
    Recorded (copyKey m dst src k) := by
  apply (marker (.inspect src k) (fun _ => rfl)).bind
  intro
  apply (ok.own src k).bind
  intro desc
  cases desc with
  | none => exact returned ()
  | some d =>
    cases visible : d.enumerable with
    | false => simp only [visible, Bool.false_eq_true, ↓reduceIte]; exact returned ()
    | true =>
      simp only [visible, ↓reduceIte]
      apply (ok.get src k (.ref src)).bind
      intro v
      exact require_logged (ok.set dst k v (.ref dst))

theorem RecordedMethods.copy_keys (ok : RecordedMethods m) (dst src : Ref) (ks : List Key) :
    Recorded (copyKeys m dst src ks) := by
  induction ks with
  | nil => exact returned ()
  | cons k ks ih => exact (ok.copy_key dst src k).bind fun _ => ih

theorem RecordedMethods.one (ok : RecordedMethods m) (dst : Ref) (source : Val) :
    Recorded (assignOne m dst source) := by
  cases source with
  | prim p => cases p <;> first | exact returned () | exact missing
  | ref src =>
    apply (ok.keys src).bind
    intro ks
    exact (marker (.keys src ks) (fun _ => rfl)).bind fun _ => ok.copy_keys dst src ks

theorem RecordedMethods.assign (ok : RecordedMethods m) (dst : Ref) (sources : List Val) :
    Recorded (objectAssign m dst sources) := by
  induction sources with
  | nil => exact returned _
  | cons v vs ih => exact (ok.one dst v).bind fun _ => ih

-- Any successful replay admits a unique heap at each event boundary,
-- even if the action ends by throwing. A subsequent call or throw
-- cannot change an earlier write without emitting another mutation.
theorem cut {a : Action α} {out : Finish α}
    (ok : Recorded a) (ran : a s = some out) (order : out.events = xs ++ ys) :
    ∃ m, replay s xs = some m ∧ replay m ys = some out.heap ∧
      ∀ n, replay s xs = some n → n = m := by
  have logged := ok s out ran
  rw [order] at logged
  obtain ⟨m, before, after⟩ := split_iff.mp logged
  exact ⟨m, before, after, fun _ other => Option.some.inj (other.symm.trans before)⟩

theorem last_write {x : Ref} {k : Key} {v : Val}
    (ran : replay s (xs ++ .define x k v :: ys) = some t)
    (last : ∀ e ∈ ys, writes x k e = false) :
    ∃ d, (t x).own k = some d ∧ d.kind = .data v true := by
  obtain ⟨m, _, after⟩ := split_iff.mp ran
  obtain ⟨n, emit, tail⟩ := Option.bind_eq_some_iff.mp after
  obtain ⟨d, obtained, changed⟩ := Option.bind_eq_some_iff.mp emit
  cases changed
  refine ⟨d, ?_, ?_⟩
  · rw [slot tail last, put_here, Obj.own_define]
  · unfold dataDescriptor at obtained
    split at obtained
    · split at obtained <;> cases obtained
      rfl
    · split at obtained <;> cases obtained
      rfl

end ECMA.Objects.Replay
