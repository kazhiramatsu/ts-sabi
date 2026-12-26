import ObjectReplay
import ObjectScriptRead

/- The event stream of any accepted script reconstructs its entire
   post-state, including mutations by getter and setter code that
   throws. These laws are independent of the postcondition verdict. -/
namespace ECMA.Objects.Script
open Replay

theorem caught_logged {a b : Action α} (first : Recorded a) (backup : Recorded b) :
    Recorded (handle a b) := by
  intro s out ran
  unfold handle at ran
  obtain ⟨r, h, step⟩ := Option.bind_eq_some_iff.mp ran
  have before := first s r h
  cases hres : r.result with
  | ok v =>
    rw [hres] at step
    cases step
    exact before
  | error e =>
    rw [hres] at step
    obtain ⟨after, done, eq⟩ := Option.bind_eq_some_iff.mp step
    cases eq
    exact split_iff.mpr ⟨r.heap, before, backup r.heap after done⟩

theorem cleanup_logged {a b : Action (Option α)} (first : Recorded a) (last : Recorded b) :
    Recorded (cleanup a b) := by
  intro s out ran
  unfold cleanup at ran
  obtain ⟨r, h, step⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨t, final, eq⟩ := Option.bind_eq_some_iff.mp step
  cases eq
  exact split_iff.mpr ⟨r.heap, first s r h, last r.heap t final⟩

theorem Expr.logged {read : ι → Action Int} (ok : ∀ i, Recorded (read i))
    (e : Expr ι) (x v : Int) : Recorded (e.eval x v read) := by
  induction e with
  | input | arg | lit => exact returned _
  | read i => exact ok i
  | add _ _ l r | sub _ _ l r =>
    apply l.bind
    intro
    apply r.bind
    exact fun _ => returned _
  | scale _ _ ih =>
    apply ih.bind
    exact fun _ => returned _

theorem unbox_logged (v : Val) : Recorded (requireBig v) := by
  cases v with
  | ref => exact thrown _
  | prim p => cases p <;> first | exact returned _ | exact thrown _

theorem no_hooks_logged : RecordedHooks Locals.noHooks := fun _ _ _ => missing

theorem data_read_logged (i : Nat) : Recorded (evalData i) :=
  (get_logged no_hooks_logged 1 _ _ _).bind unbox_logged

theorem writes_logged (x v : Int) (ws : List Update) : Recorded (applyWrites x v ws) := by
  induction ws with
  | nil => exact returned ()
  | cons w rest ih =>
    apply (w.rhs.logged data_read_logged x v).bind
    intro
    apply (require_logged (set_logged no_hooks_logged 1 _ _ _ _)).bind
    exact fun _ => ih

theorem Getter.logged (g : Getter) (x : Int) : Recorded (g.invoke x) := by
  apply (writes_logged x 0 g.updates).bind
  intro
  apply (g.value.logged data_read_logged x 0).bind
  intro
  split
  · exact thrown _
  · exact returned _

theorem Setter.logged (body : Setter) (x v : Int) : Recorded (body.invoke x v) := by
  apply (writes_logged x v body.updates).bind
  intro
  cases body.throws with
  | none => exact returned _
  | some e =>
    apply (e.logged data_read_logged x v).bind
    exact fun _ => thrown _

theorem Code.logged (c : Code) (x : Int) : RecordedHooks (c.hooks x) := by
  intro fn self args
  simp only [hooks]
  split
  · split
    · exact Getter.logged _ _
    · exact missing
  · split
    · split
      · exact Setter.logged _ _ _
      · exact missing
    · exact missing
  · exact missing

theorem Code.get_logged (c : Code) (x : Int) (p : Place) : Recorded (c.get x p) :=
  (Replay.get_logged (c.logged x) 1 _ _ _).bind unbox_logged

theorem Stmt.logged (body : Stmt) (c : Code) (x : Int) : Recorded (body.exec c x) := by
  induction body with
  | skip => exact returned _
  | write dst e =>
    apply (e.logged (c.get_logged x) x 0).bind
    intro
    apply (require_logged (set_logged (c.logged x) 1 _ _ _ _)).bind
    exact fun _ => returned _
  | discard e =>
    apply (e.logged (c.get_logged x) x 0).bind
    exact fun _ => returned _
  | assign dst sources =>
    apply ((methods (c.logged x) 1).assign dst.addr _).bind
    exact fun _ => returned _
  | exit e =>
    apply (e.logged (c.get_logged x) x 0).bind
    exact fun _ => returned _
  | raise e =>
    apply (e.logged (c.get_logged x) x 0).bind
    exact fun _ => thrown _
  | seq _ _ l r =>
    apply l.bind
    intro opt
    cases opt
    · exact r
    · exact returned _
  | handle _ _ l r => exact caught_logged l r
  | cleanup _ _ l r => exact cleanup_logged l r

theorem Program.replayed (p : Program) (x : Int) :
    replay (p.allocate x) (p.out x).events = some (p.out x).heap :=
  p.body.logged p.code x _ _ (p.executes x)

theorem Program.frame (p : Program) (x : Int) {addr : Ref}
    (untouched : ∀ e ∈ (p.out x).events, touches addr e = false) :
    (p.out x).heap addr = p.allocate x addr :=
  Replay.frame (p.replayed x) untouched

theorem Program.slot (p : Program) (x : Int) {addr : Ref} {k : Key}
    (untouched : ∀ e ∈ (p.out x).events, Replay.writes addr k e = false) :
    ((p.out x).heap addr).own k = (p.allocate x addr).own k :=
  Replay.slot (p.replayed x) untouched

theorem Program.prefix_state (p : Program) (x : Int) {before after : List Event}
    (order : (p.out x).events = before ++ after) :
    ∃ m, replay (p.allocate x) before = some m ∧ replay m after = some (p.out x).heap ∧
      ∀ n, replay (p.allocate x) before = some n → n = m :=
  Replay.cut (p.body.logged p.code x) (p.executes x) order

theorem Program.retained (p : Program) (x : Int) {before after : List Event} {i : Nat} {v : Int}
    (order : (p.out x).events = before ++ .define (dataRef i) Classes.key (.big v) :: after)
    (last : ∀ e ∈ after, Replay.writes (dataRef i) Classes.key e = false) :
    ownBig (p.out x).heap i = some v := by
  have ran := p.replayed x
  rw [order] at ran
  obtain ⟨d, found, kind⟩ := last_write ran last
  simp [ownBig, found, kind, Val.big]

theorem Program.initial_retained (p : Program) (x : Int) {i : Nat}
    (kept : ∀ e ∈ (p.out x).events, Replay.writes (dataRef i) Classes.key e = false) :
    ownBig (p.out x).heap i = some ((p.initExpr i).eval x 0) := by
  have unchanged : ownBig (p.out x).heap i = ownBig (p.allocate x) i := by
    unfold ownBig
    rw [p.slot x kept]
  simp [unchanged, p.allocated, ownBig_at, initial]

theorem Corresponds.replayed {ts js : List Nat} {f : File} (pair : Corresponds ts js f) (x : Int) :
    ∃ out, runFile (readTS ts) f.name x = some out ∧ runFile (readJS js) f.name x = some out ∧
      observe x f.indices out = some (f.observation x) ∧
      replay (f.program.allocate x) out.events = some out.heap := by
  obtain ⟨src, dst, obs⟩ := pair.executed x
  exact ⟨_, src, dst, obs, f.program.replayed x⟩

theorem Corresponds.partial_commit {ts js : List Nat} {f : File} (pair : Corresponds ts js f)
    {x : Int} {out : Finish (Option Int)}
    (ran : runFile (readJS js) f.name x = some out)
    {before after : List Event} {i : Nat} {v : Int}
    (order : out.events = before ++ .define (dataRef i) Classes.key (.big v) :: after)
    (last : ∀ e ∈ after, Replay.writes (dataRef i) Classes.key e = false) :
    runFile (readTS ts) f.name x = some out ∧ ownBig out.heap i = some v := by
  obtain ⟨src, dst, _⟩ := pair.executed x
  obtain rfl := Option.some.inj (ran.symm.trans dst)
  exact ⟨src, f.program.retained x order last⟩

end ECMA.Objects.Script
