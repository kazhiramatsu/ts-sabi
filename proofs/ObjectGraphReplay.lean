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
    exact fun _ => Replay.get_logged no_hooks_logged _ _ _ _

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

theorem ArrayOps.Mutation.logged (op : ArrayOps.Mutation) (x : Int) (vars : Vars Val)
    (r : Ref) (n : Nat) : Recorded (op.exec x vars r n) := by
  apply (op.argument.logged x vars).bind
  intro value
  apply (confirm_logged r n).bind
  intro
  apply (ArrayOps.perform_logged r value _).bind
  exact fun _ => returned _

theorem ArrayOps.Copy.logged (op : ArrayOps.Copy) (x : Int) (vars : Vars Val)
    (src dst : Ref) (n : Nat) : Recorded (op.exec x vars src dst n) := by
  apply (op.argument.logged x vars).bind
  intro value
  apply (confirm_logged src n).bind
  intro
  cases op.runtime n with
  | none => exact thrown _
  | some routes =>
    apply (ArrayOps.collect_logged src value routes).bind
    intro raw
    apply (fill_logged dst (reindex raw)).bind
    exact fun _ => returned _

theorem ArrayOps.evaluateArgs_logged (x : Int) (vars : Vars Val) (args : List Term) :
    Recorded (ArrayOps.evaluateArgs x vars args) := by
  induction args with
  | nil => exact returned _
  | cons arg rest ih =>
    apply (arg.logged x vars).bind
    intro
    apply ih.bind
    exact fun _ => returned _

theorem ArrayOps.Patch.logged (op : ArrayOps.Patch) (x : Int) (vars : Vars Val)
    (src dst : Ref) (n : Nat) : Recorded (op.exec x vars src dst n) := by
  apply (ArrayOps.evaluateArgs_logged x vars op.parts).bind
  intro values
  apply (confirm_logged src n).bind
  intro
  apply (ArrayOps.result_logged src n _ _ values op.mutating).bind
  intro raw
  apply (fill_logged dst (reindex raw)).bind
  intro
  apply (ArrayOps.commit_logged src dst n _ _ values op.mutating).bind
  exact fun _ => returned _

theorem ArrayOps.Projection.logged (body : ArrayOps.Projection) (x : Int) (vars : Vars Val) :
    Recorded (body.call x vars) := by
  cases body with
  | single term =>
    apply (term.logged x vars).bind
    exact fun _ => returned _
  | flatten term =>
    apply (term.logged x vars).bind
    exact ArrayOps.flatten_logged 1
  | literal terms => exact ArrayOps.evaluateArgs_logged x vars terms

theorem ArrayOps.Mapper.visit_logged (op : ArrayOps.Mapper) (x : Int) (vars : Vars Val)
    (src : Ref) (indices : List Nat) : Recorded (op.visit x vars src indices) := by
  induction indices with
  | nil => exact returned _
  | cons i tail ih =>
    apply (Replay.get_logged no_hooks_logged 1 src _ _).bind
    intro elem
    apply (op.projection.logged x (bindVar vars op.slot elem)).bind
    intro
    apply ih.bind
    exact fun _ => returned _

theorem ArrayOps.Mapper.logged (op : ArrayOps.Mapper) (x : Int) (vars : Vars Val)
    (src dst : Ref) (n : Nat) : Recorded (op.exec x vars src dst n) := by
  apply (confirm_logged src n).bind
  intro
  apply (op.visit_logged x vars src (List.range n)).bind
  intro raw
  apply (fill_logged dst (reindex raw)).bind
  exact fun _ => returned _

theorem ArrayOps.Predicate.call_logged (p : ArrayOps.Predicate) (x : Int) (vars : Vars Val)
    (element : Val) : Recorded (p.call x vars element) := by
  let scope := bindVar vars p.slot element
  apply (p.left.logged x scope).bind
  intro a
  apply (p.right.logged x scope).bind
  intro b
  cases p.relation.eval a b with
  | none => exact missing
  | some keep => exact returned _

theorem ArrayOps.Predicate.visit_logged (op : ArrayOps.Predicate) (x : Int) (vars : Vars Val)
    (src : Ref) (indices : List Nat) : Recorded (op.visit x vars src indices) := by
  induction indices with
  | nil => exact returned _
  | cons i tail ih =>
    apply (Replay.get_logged no_hooks_logged 1 src _ _).bind
    intro elem
    apply (op.call_logged x vars elem).bind
    intro
    apply ih.bind
    exact fun _ => returned _

theorem ArrayOps.Predicate.logged (op : ArrayOps.Predicate) (x : Int) (vars : Vars Val)
    (src dst : Ref) (n : Nat) : Recorded (op.exec x vars src dst n) := by
  apply (confirm_logged src n).bind
  intro
  apply (op.visit_logged x vars src (List.range n)).bind
  intro raw
  apply (fill_logged dst (reindex raw)).bind
  exact fun _ => returned _

theorem ArrayOps.Join.logged (op : ArrayOps.Join) (x : Int) (vars : Vars Val)
    (src dst : Ref) : Recorded (op.exec x vars src dst) := by
  have collect : Recorded (op.collect x vars src) := by
    apply (ArrayOps.evaluateArgs_logged x vars op.inputs).bind
    exact fun _ => ArrayOps.traverse_logged (ArrayOps.flatten_logged _) _
  apply collect.bind
  intro raw
  apply (fill_logged dst (reindex raw)).bind
  exact fun _ => returned _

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

theorem Update.logged (u : Update) (x : Int) (vars : Vars Val) : Recorded (u.exec x vars) := by
  cases u with
  | bind _ rhs =>
    apply (rhs.logged x vars).bind
    exact fun _ => returned _
  | set target k rhs =>
    apply ((target.logged vars).bind ref_logged).bind
    intro
    apply (rhs.logged x vars).bind
    intro
    apply (require_logged (Replay.set_logged no_hooks_logged _ _ _ _ _)).bind
    exact fun _ => returned _

theorem Update.run_logged (body : List Update) (x : Int) (vars : Vars Val) :
    Recorded (Update.run x vars body) := by
  induction body generalizing vars with
  | nil => exact returned _
  | cons u _ ih => exact (u.logged x vars).bind ih

theorem ArrayOps.Each.visit_logged (op : ArrayOps.Each) (x : Int) (vars : Vars Val)
    (src : Ref) (indices : List Nat) : Recorded (op.visit x vars src indices) := by
  induction indices generalizing vars with
  | nil => exact returned _
  | cons i tail ih =>
    apply (Replay.get_logged no_hooks_logged 1 src _ _).bind
    intro v
    apply (Update.run_logged op.body x (bindVar vars op.slot v)).bind
    exact fun changed => ih (restore op.slot vars changed)

theorem ArrayOps.Each.invoke_logged (op : ArrayOps.Each) (x : Int) (vars : Vars Val)
    (src : Ref) (n : Nat) : Recorded (op.invoke x vars src n) := by
  apply (confirm_logged src n).bind
  intro
  apply (op.visit_logged x vars src (List.range n)).bind
  exact fun _ => returned _

theorem ArrayOps.Each.logged (op : ArrayOps.Each) (x : Int) (vars : Vars Val)
    (src : Ref) (n : Nat) : Recorded (op.exec x vars src n) :=
  (op.invoke_logged x vars src n).bind fun _ => returned _

theorem ArrayOps.Fold.visit_logged (op : ArrayOps.Fold) (x : Int) (vars : Vars Val)
    (src : Ref) (acc : Val) (indices : List Nat) : Recorded (op.visit x vars src acc indices) := by
  induction indices generalizing acc with
  | nil => exact returned _
  | cons i tail ih =>
    apply (Replay.get_logged no_hooks_logged 1 src _ _).bind
    intro v
    exact (op.body.logged x (op.locals vars acc v)).bind ih

theorem ArrayOps.Fold.logged (op : ArrayOps.Fold) (x : Int) (vars : Vars Val)
    (src : Ref) (n : Nat) : Recorded (op.exec x vars src n) := by
  unfold ArrayOps.Fold.exec
  cases op.initial with
  | some seed =>
    apply (seed.logged x vars).bind
    intro acc
    apply (confirm_logged src n).bind
    exact fun _ => op.visit_logged x vars src acc (op.order n)
  | none =>
    apply (confirm_logged src n).bind
    intro
    cases op.order n with
    | nil => exact thrown _
    | cons i rest =>
      apply (Replay.get_logged no_hooks_logged 1 src _ _).bind
      exact fun acc => op.visit_logged x vars src acc rest

theorem Stmt.logged (stmt : Stmt) (x : Int) (vars : Vars Val) : Recorded (stmt.exec x vars) := by
  cases stmt with
  | recordSource p _ =>
    apply ((p.logged vars).bind ref_logged).bind
    intro
    split
    · exact returned _
    · exact missing
  | bind id rhs => exact (Update.bind id rhs).logged x vars
  | spread _ dst mode source =>
    apply ((source.logged vars).bind ref_logged).bind
    intro src
    apply (mode.logged dst src).bind
    exact fun _ => Replay.returned _
  | merge _ dst m =>
    apply (m.logged x vars dst).bind
    exact fun _ => returned _
  | mutate dst n op =>
    apply (op.logged x vars dst n).bind
    exact fun _ => returned _
  | copyArray src dst n op =>
    apply (op.logged x vars src dst n).bind
    exact fun _ => returned _
  | patchArray src dst n op =>
    apply (op.logged x vars src dst n).bind
    exact fun _ => returned _
  | foldArray _ src n op =>
    apply (op.logged x vars src n).bind
    exact fun _ => returned _
  | forEach src n op => exact op.logged x vars src n
  | mapArray src dst n op =>
    apply (op.logged x vars src dst n).bind
    exact fun _ => returned _
  | filterArray src dst n op =>
    apply (op.logged x vars src dst n).bind
    exact fun _ => returned _
  | joinArray src dst op =>
    apply (op.logged x vars src dst).bind
    exact fun _ => returned _
  | init dst m =>
    apply (m.logged x vars dst).bind
    exact fun _ => returned _
  | set target k rhs => exact (Update.set target k rhs).logged x vars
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
