import ObjectGraphExec

/- An assignment first captures the receiver, and a call evaluates
   arguments from left to right. A literal with nested parts may need
   private initialization steps. The reader checks preservation of
   previously evaluated paths at each such boundary. Moving the
   corresponding reads past these steps then preserves arbitrary
   continuations, including their exceptions and write logs. -/
namespace ECMA.Objects.Graph

def stable (s : Store) (env : Symbols) (after : Frame) (paths : List Path) : Bool :=
  match paths.mapM (Path.address s env) with
  | none => false
  | some refs => paths.mapM (Path.address after.delta.store after.vars) == some refs

theorem stable_iff {s : Store} {env : Symbols} {after : Frame} {paths : List Path} :
    stable s env after paths = true ↔ ∃ refs,
      paths.mapM (Path.address s env) = some refs ∧
      paths.mapM (Path.address after.delta.store after.vars) = some refs := by
  unfold stable
  cases paths.mapM (Path.address s env) <;> simp

-- A read is effect-free on either side of the initialization. This
-- permits any subsequent action, even one with an abrupt completion.
theorem exchange {before : Action α} {later : β → Action α} {init : Action β} {s t : Heap}
    {v : α} {w : β} {events : List Event}
    (first : before s = some ⟨s, .ok v, []⟩)
    (prepared : init s = some ⟨t, .ok w, events⟩)
    (last : later w t = some ⟨t, .ok v, []⟩)
    (next : β → α → Action γ) :
    (before >>= fun a => init >>= fun b => next b a) s =
      (init >>= fun b => later b >>= fun a => next b a) s := by
  change bindAction before (fun a => bindAction init (fun b => next b a)) s =
    bindAction init (fun b => bindAction (later b) (fun a => next b a)) s
  cases h : next w v t <;> simp [bindAction, first, prepared, last, h]

variable {s : Store} {env : Symbols} {after : Frame} {inits : List Stmt}

theorem arguments_captured {paths : List Path}
    (prepared : steps s env inits = some after) (held : stable s env after paths = true)
    (x : Int) (next : Vars Val → List Val → Action α) :
    (capture (concrete x env) paths >>= fun args =>
      run x (concrete x env) inits >>= fun vars => next vars args) (heap s x) =
    (run x (concrete x env) inits >>= fun vars =>
      capture vars paths >>= fun args => next vars args) (heap s x) := by
  obtain ⟨refs, initial, final⟩ := stable_iff.mp held
  exact exchange (later := fun v => capture v paths) (capture_at initial x) ((steps_exact prepared).2 x) (capture_at final x) next

theorem destination_captured {p : Path}
    (prepared : steps s env inits = some after) (held : stable s env after [p] = true)
    (x : Int) (next : Vars Val → Ref → Action α) :
    (p.receiver (concrete x env) >>= fun r =>
      run x (concrete x env) inits >>= fun vars => next vars r) (heap s x) =
    (run x (concrete x env) inits >>= fun vars =>
      p.receiver vars >>= fun r => next vars r) (heap s x) := by
  obtain ⟨refs, left, right⟩ := stable_iff.mp held
  cases a : p.address s env with
  | none => simp [List.mapM_cons, a] at left
  | some r =>
    cases b : p.address after.delta.store after.vars with
    | none => simp [List.mapM_cons, b] at right
    | some j =>
      simp [List.mapM_cons, a] at left
      simp [List.mapM_cons, b] at right
      have eq : j = r := List.cons.inj (right.trans left.symm) |>.1
      subst j
      exact exchange (later := fun v => p.receiver v) (Path.address_at a x) ((steps_exact prepared).2 x) (Path.address_at b x) next

def canDelay (s : Store) (prior inits : List Stmt) (paths : List Path) : Bool :=
  (do
    let start ← steps s empty prior
    let finish ← steps start.delta.store start.vars inits
    return stable start.delta.store start.vars finish paths : Option Bool).getD false

theorem canDelay_iff {prior : List Stmt} {paths : List Path} :
    canDelay s prior inits paths = true ↔ ∃ start finish,
      steps s empty prior = some start ∧
      steps start.delta.store start.vars inits = some finish ∧
      stable start.delta.store start.vars finish paths = true := by
  unfold canDelay
  cases steps s empty prior with
  | none => simp
  | some mid =>
    cases h : steps mid.delta.store mid.vars inits <;> simp [h]

end ECMA.Objects.Graph
