import ObjectGraphExec
import ObjectScriptReplay

/- Replay does not depend on whether several paths reach the same
   object. It is the receiver's identity at each event that matters. -/
namespace ECMA.Objects.Graph
open Replay
open Script (no_hooks_logged unbox_logged)

theorem ref_logged (v : Val) : Recorded (asRef v) := by
  cases v
  · exact missing
  · exact returned _

theorem Path.logged (p : Path) (vars : Vars Val) : Recorded (p.eval vars) := by
  induction p with
  | root => exact returned _
  | slot i =>
    simp only [Path.eval]
    cases vars i
    · exact missing
    · exact returned _
  | field _ _ ih =>
    apply ih.bind
    intro v
    apply (ref_logged v).bind
    exact fun _ => get_logged no_hooks_logged _ _ _ _

theorem Path.scalar_logged (vars : Vars Val) (p : Path) : Recorded (p.bigint vars) :=
  (p.logged vars).bind unbox_logged

theorem Term.logged (t : Term) (x : Int) (vars : Vars Val) : Recorded (t.eval x vars) := by
  induction t with
  | path p => exact p.logged vars
  | arith e =>
    apply (e.logged (Path.scalar_logged vars) x 0).bind
    exact fun _ => returned _
  | branch _ l r _ _ a b =>
    apply (l.logged vars).bind
    intro
    apply (r.logged vars).bind
    intro
    split
    · exact a
    · exact b

theorem capture_logged (vars : Vars Val) (sources : List Path) : Recorded (capture vars sources) := by
  induction sources with
  | nil => exact returned _
  | cons p rest ih =>
    apply (p.logged vars).bind
    intro
    apply ih.bind
    exact fun _ => returned _

theorem Piece.logged (part : Piece) (x : Int) (vars : Vars Val) :
    Recorded (part.exec x vars) := by
  cases part with
  | entry _ rhs =>
    apply (rhs.logged x vars).bind
    exact fun _ => returned _
  | source mode path =>
    apply ((path.logged vars).bind ref_logged).bind
    intro src
    cases mode with
    | object excluded => exact object_logged src excluded
    | array n => exact elements_logged src n _
    | tail n skip =>
      apply (elements_logged src n _).bind
      exact fun _ => returned _

theorem collectPieces_logged (parts : List Piece) (x : Int) (vars : Vars Val) :
    Recorded (collectPieces x vars parts) := by
  induction parts with
  | nil => exact returned _
  | cons part rest ih =>
    apply (part.logged x vars).bind
    intro
    apply ih.bind
    exact fun _ => returned _

theorem Merge.logged (m : Merge) (x : Int) (vars : Vars Val) (dst : Ref) :
    Recorded (m.exec x vars dst) := by
  apply (collectPieces_logged m.parts x vars).bind
  exact fun _ => fill_logged dst _

theorem Application.logged (a : Application) (vars : Vars Val) : Recorded (a.exec vars) := by
  apply ((a.target.base.logged vars).bind ref_logged).bind
  intro dst
  apply (capture_logged vars a.args).bind
  intro args
  apply Replay.Recorded.bind
  · cases a.target with
    | existing => exact (methods no_hooks_logged 1).assign dst args
    | fresh => exact (methods no_hooks_logged 2).assign dst args
  · exact fun _ => returned _

theorem Stmt.logged (stmt : Stmt) (x : Int) (vars : Vars Val) : Recorded (stmt.exec x vars) := by
  cases stmt with
  | recordSource p _ =>
    apply ((p.logged vars).bind ref_logged).bind
    intro
    split
    · exact returned _
    · exact missing
  | bind _ rhs =>
    apply (rhs.logged x vars).bind
    exact fun _ => returned _
  | spread _ dst mode source =>
    apply ((source.logged vars).bind ref_logged).bind
    intro src
    apply (mode.logged dst src).bind
    exact fun _ => Replay.returned _
  | merge _ dst m =>
    apply (m.logged x vars dst).bind
    exact fun _ => returned _
  | init dst m =>
    apply (m.logged x vars dst).bind
    exact fun _ => returned _
  | set target k rhs =>
    apply ((target.logged vars).bind ref_logged).bind
    intro
    apply (rhs.logged x vars).bind
    intro
    apply (require_logged (set_logged no_hooks_logged _ _ _ _ _)).bind
    exact fun _ => returned _
  | assignResult a => exact a.logged vars
  | assign target sources =>
    apply ((target.logged vars).bind ref_logged).bind
    intro
    apply (capture_logged vars sources).bind
    intro
    apply ((methods no_hooks_logged 1).assign _ _).bind
    exact fun _ => returned _

theorem run_logged (stmts : List Stmt) (x : Int) (vars : Vars Val) : Recorded (run x vars stmts) := by
  induction stmts generalizing vars with
  | nil => exact returned _
  | cons stmt _ ih => exact (stmt.logged x vars).bind ih

theorem Program.logged (p : Program) (x : Int) : Recorded (p.invoke x) :=
  (run_logged p.stmts x empty).bind fun vars => (p.result.logged x vars).bind unbox_logged

theorem Program.replayed {p : Program} {m : Summary} (ok : p.summary = some m) (x : Int) :
    replay (allocate p.cells x) (m.out x).events = some (m.out x).heap :=
  p.logged x _ _ ((Program.exact ok).2 x)

theorem Program.frame {p : Program} {m : Summary} (ok : p.summary = some m) (x : Int) {addr : Ref}
    (untouched : ∀ e ∈ (m.out x).events, touches addr e = false) :
    (m.out x).heap addr = allocate p.cells x addr :=
  Replay.frame (Program.replayed ok x) untouched

theorem Program.slot {p : Program} {m : Summary} (ok : p.summary = some m) (x : Int)
    {addr : Ref} {k : Key}
    (untouched : ∀ e ∈ (m.out x).events, writes addr k e = false) :
    ((m.out x).heap addr).own k = (allocate p.cells x addr).own k :=
  Replay.slot (Program.replayed ok x) untouched


-- The value bound by Object.assign is the captured receiver even if
-- a target path is also mentioned by a source. No other binding changes.
theorem Application.bound {a : Application} {s : Store} {env : Symbols} {d : Frame}
    (ok : a.reduce s env = some d) :
    ∃ dst, a.target.base.address s env = some dst ∧ d.vars a.id = some (.ref dst) ∧
      ∀ j, j ≠ a.id → d.vars j = env j := by
  obtain ⟨dst, found, more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨refs, _, rest⟩ := Option.bind_eq_some_iff.mp more
  split at rest
  · obtain ⟨delta, _, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact ⟨dst, found, by simp [bindVar], fun _ ne => binding_frame ne⟩
  · contradiction

theorem Application.replayed_empty {a : Application} {s : Store} {env : Symbols} {d : Frame}
    {dst : Ref} (ok : a.reduce s env = some d) (new : a.target = .fresh dst) (x : Int) :
    replay (put (heap s x) dst {proto := some 0}) (d.out x).events = some (d.out x).heap :=
  a.logged (concrete x env) _ _ ((Application.from_empty ok new).2 x)

end ECMA.Objects.Graph
