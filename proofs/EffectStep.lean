import EffectSyntax
import EcmaEvaluate

/- JSCert's assignment rules separate computing a new value from
   committing the write. A completion always carries the state reached
   at that point. This fragment has mutable lexical bindings only, so
   the store is a map of binding names to unbounded integers. A write
   trace records successful assignments in execution order. -/
namespace ECMA.Effect
open Primitive

abbrev Store := Ident → Int
abbrev Trace := List (Ident × Int)

def put (s : Store) (name : Ident) (v : Int) : Store :=
  fun key => if key = name then v else s key

def snapshot (names : List Ident) (s : Store) : List Int := names.map s

def environment (names : List Ident) (vars : Locals) (s : Store) : Env :=
  ⟨[], [], vars ++ names.map (fun name => (name, .big (s name)))⟩

def Evaluates (names : List Ident) (vars : Locals) (s : Store) (e : Expr) (c : Completion) : Prop :=
  Red [] (.eval (environment names vars s) e []) c

structure Finish where
  store : Store
  result : Completion
  writes : Trace

def stop (s : Store) (c : Completion) : Finish := ⟨s, c, []⟩
def record (name : Ident) (v : Int) (out : Finish) : Finish :=
  { out with writes := (name, v) :: out.writes }

-- Names and the store are separate. A reader can only evaluate globals
-- in the module, yet a frame theorem can quantify over every other name.
inductive Exec (names : List Ident) : Locals → Store → Stmt → Finish → Prop where
  | ret (read : Evaluates names vars s e c) :
      Exec names vars s (.ret e) (stop s c)
  | write (read : Evaluates names vars s e (.ok (.big v)))
      (rest : Exec names vars (put s name v) next out) :
      Exec names vars s (.write name e next) (record name v out)
  | writeError (read : Evaluates names vars s e (.error err)) :
      Exec names vars s (.write name e next) (stop s (.error err))
  | bind (read : Evaluates names vars s e (.ok v))
      (rest : Exec names ((name, v) :: vars) s next out) :
      Exec names vars s (.bind name e next) out
  | bindError (read : Evaluates names vars s e (.error err)) :
      Exec names vars s (.bind name e next) (stop s (.error err))
  | yes (read : Evaluates names vars s e (.ok v)) (test : truthy v = true)
      (rest : Exec names vars s a out) :
      Exec names vars s (.branch e a b) out
  | no (read : Evaluates names vars s e (.ok v)) (test : truthy v = false)
      (rest : Exec names vars s b out) :
      Exec names vars s (.branch e a b) out
  | testError (read : Evaluates names vars s e (.error err)) :
      Exec names vars s (.branch e a b) (stop s (.error err))

variable {names : List Ident} {vars : Locals} {s : Store} {e : Expr}
  {body : Stmt} {out : Finish} {c d : Completion}

theorem Evaluates.unique (x : Evaluates names vars s e c) (y : Evaluates names vars s e d) :
    c = d := Red.unique x y

theorem Exec.unique (x : Exec names vars s body out) (y : Exec names vars s body other) :
    out = other := by
  induction x generalizing other <;> cases y <;> grind [Evaluates.unique]

def replay : Store → Trace → Store
  | s, [] => s
  | s, (name, v) :: rest => replay (put s name v) rest

theorem Exec.replay (h : Exec names vars s body out) :
    out.store = Effect.replay s out.writes := by
  induction h <;> first | rfl | assumption

theorem Exec.written (h : Exec names vars s body out) :
    ∀ event ∈ out.writes, event.1 ∈ body.writes := by
  induction h <;> simp_all [stop, record, Stmt.writes]
  all_goals grind

theorem replay_frame (s : Store) (xs : Trace) (name : Ident)
    (unchanged : ∀ event ∈ xs, event.1 ≠ name) : replay s xs name = s name := by
  induction xs generalizing s with
  | nil => rfl
  | cons event rest ih =>
    obtain ⟨x, v⟩ := event
    rw [replay, ih _ (fun ev hm => unchanged ev (List.mem_cons_of_mem _ hm))]
    have ne : name ≠ x := Ne.symm (unchanged _ List.mem_cons_self)
    simp [put, ne]

theorem Exec.untouched (h : Exec names vars s body out) (name : Ident)
    (noWrite : ∀ event ∈ out.writes, event.1 ≠ name) : out.store name = s name := by
  rw [h.replay, replay_frame _ _ _ noWrite]

theorem Exec.frame (h : Exec names vars s body out) (name : Ident)
    (outside : name ∉ body.writes) : out.store name = s name := by
  apply h.untouched
  exact fun ev mem eq => outside (eq ▸ h.written ev mem)

theorem Exec.pure (h : Exec names vars s body out) (pure : body.writes = []) :
    out.store = s ∧ out.writes = [] := by
  have empty : out.writes = [] := List.eq_nil_iff_forall_not_mem.mpr fun ev mem =>
    List.not_mem_nil (pure ▸ h.written ev mem)
  exact ⟨by rw [h.replay, empty]; rfl, empty⟩

-- Unsupported source constructs have no interpretation. They cannot
-- be reported as a JavaScript error by this executable semantics.
def evaluate (names : List Ident) (vars : Locals) (s : Store) (e : Expr) :=
  Eval.expr [] (Eval.eval [] 0) (environment names vars s) e

def execute (names : List Ident) (vars : Locals) (s : Store) : Stmt → Option Finish
  | .ret e => (evaluate names vars s e).map (stop s)
  | .write name e next => do
    match ← evaluate names vars s e with
    | .ok (.big v) => (execute names vars (put s name v) next).map (record name v)
    | .ok _ => none
    | .error err => some (stop s (.error err))
  | .bind name e next => do
    match ← evaluate names vars s e with
    | .ok v => execute names ((name, v) :: vars) s next
    | .error err => some (stop s (.error err))
  | .branch test yes no => do
    match ← evaluate names vars s test with
    | .ok v => if truthy v then execute names vars s yes else execute names vars s no
    | .error err => some (stop s (.error err))

theorem evaluate_sound (h : evaluate names vars s e = some c) : Evaluates names vars s e c := by
  apply Eval.expr_sound (Eval.eval_sound [] 0) (environment names vars s) e h (k := [])
  cases c with
  | ok => exact .done
  | error => exact .abrupt

theorem execute_sound (h : execute names vars s body = some out) : Exec names vars s body out := by
  induction body generalizing vars s out with
  | ret e =>
    obtain ⟨_, answer, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .ret (evaluate_sound answer)
  | write x e next ih =>
    rw [execute] at h
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
    cases c with
    | error => cases h; exact .writeError (evaluate_sound hc)
    | ok v =>
      cases v <;> try contradiction
      obtain ⟨_, rest, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .write (evaluate_sound hc) (ih rest)
  | bind x e next ih =>
    rw [execute] at h
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
    cases c with
    | error => cases h; exact .bindError (evaluate_sound hc)
    | ok => exact .bind (evaluate_sound hc) (ih h)
  | branch e a b yes no =>
    rw [execute] at h
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
    cases c with
    | error => cases h; exact .testError (evaluate_sound hc)
    | ok v =>
      cases test : truthy v with
      | true => exact .yes (evaluate_sound hc) test (yes (by simpa [test] using h))
      | false => exact .no (evaluate_sound hc) test (no (by simpa [test] using h))

end ECMA.Effect
