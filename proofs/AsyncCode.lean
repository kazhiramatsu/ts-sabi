import AsyncFunctionLaws
import EffectStep

/- A closed bigint fragment for async source programs. The arithmetic
   evaluator is total because its only operations are negation, addition,
   subtraction and multiplication. Comparison and Boolean connectives
   are checked against ECMA's untyped expression semantics below. -/
namespace ECMA.AsyncFunctions
open Objects

inductive Arithmetic where
  | var (name : Ident)
  | big (n : Int)
  | neg (x : Arithmetic)
  | add (x y : Arithmetic)
  | sub (x y : Arithmetic)
  | mul (x y : Arithmetic)
  deriving DecidableEq

def Arithmetic.eval (s : Effect.Store) : Arithmetic → Int
  | .var name => s name
  | .big n => n
  | .neg x => -x.eval s
  | .add x y => x.eval s + y.eval s
  | .sub x y => x.eval s - y.eval s
  | .mul x y => x.eval s * y.eval s

def Arithmetic.expr : Arithmetic → Expr
  | .var name => .var name
  | .big n => .lit (.big n)
  | .neg x => .una .neg x.expr
  | .add x y => .bin .add x.expr y.expr
  | .sub x y => .bin .sub x.expr y.expr
  | .mul x y => .bin .mul x.expr y.expr

def Arithmetic.names : Arithmetic → List Ident
  | .var name => [name]
  | .big _ => []
  | .neg x => x.names
  | .add x y | .sub x y | .mul x y => x.names ++ y.names

inductive Comparison where
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq

def Comparison.op : Comparison → Source.Scalar.Binary
  | .eq => .eq
  | .ne => .ne
  | .lt => .lt
  | .le => .le
  | .gt => .gt
  | .ge => .ge

def Comparison.eval (x y : Int) : Comparison → Bool
  | .eq => x == y
  | .ne => !(x == y)
  | .lt => decide (x < y)
  | .le => decide (x ≤ y)
  | .gt => decide (x > y)
  | .ge => decide (x ≥ y)

inductive Condition where
  | bool (flag : Bool)
  | compare (op : Comparison) (x y : Arithmetic)
  | not (c : Condition)
  | and (l r : Condition)
  | or (l r : Condition)
  | branch (c y n : Condition)
  deriving DecidableEq

def Condition.eval (s : Effect.Store) : Condition → Bool
  | .bool flag => flag
  | .compare op x y => op.eval (x.eval s) (y.eval s)
  | .not c => !(c.eval s)
  | .and l r => l.eval s && r.eval s
  | .or l r => l.eval s || r.eval s
  | .branch c y n => if c.eval s then y.eval s else n.eval s

def Condition.expr : Condition → Expr
  | .bool flag => .lit (.bool flag)
  | .compare op x y => .bin op.op x.expr y.expr
  | .not c => .una .not c.expr
  | .and l r => .bin .andOp l.expr r.expr
  | .or l r => .bin .orOp l.expr r.expr
  | .branch c y n => .cond c.expr y.expr n.expr

def Condition.names : Condition → List Ident
  | .bool _ => []
  | .compare _ x y => x.names ++ y.names
  | .not c => c.names
  | .and l r => l.names ++ r.names
  | .or l r => l.names ++ r.names
  | .branch c y n => c.names ++ y.names ++ n.names

private theorem lookup (s : Effect.Store) (xs : List Ident) (n : Ident) (mem : n ∈ xs) :
    (Effect.environment xs [] s).locals.lookup n = some (.big (s n)) := by
  simp only [Effect.environment, List.nil_append]
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    by_cases same : n = x
    · subst n; exact List.lookup_cons_self
    · rw [List.map_cons, List.lookup_cons, beq_eq_false_iff_ne.mpr same]
      exact ih ((List.mem_cons.mp mem).resolve_left same)

private theorem left_names {a b names : List Ident} (all : a ++ b ⊆ names) : a ⊆ names :=
  fun _ h => all (List.mem_append_left _ h)

private theorem right_names {a b names : List Ident} (all : a ++ b ⊆ names) : b ⊆ names :=
  fun _ h => all (List.mem_append_right _ h)

theorem Arithmetic.agrees (s : Effect.Store) (e : Arithmetic) {names : List Ident}
    (closed : e.names ⊆ names) :
    Effect.evaluate names [] s e.expr = some (.ok (.big (e.eval s))) := by
  unfold Effect.evaluate
  induction e with
  | var name =>
    simp only [expr, Eval.expr, eval, lookup s names name (closed List.mem_cons_self)]
  | big => rfl
  | neg _ ih => simp only [expr, Eval.expr, ih closed, Eval.seq, eval]; rfl
  | add _ _ ihl ihr | sub _ _ ihl ihr | mul _ _ ihl ihr =>
    simp only [Arithmetic.names] at closed
    simp only [expr, Eval.expr, ihl (left_names closed), ihr (right_names closed), eval]
    rfl

theorem Condition.agrees (s : Effect.Store) (c : Condition) {names : List Ident}
    (closed : c.names ⊆ names) :
    Effect.evaluate names [] s c.expr = some (.ok (.bool (c.eval s))) := by
  unfold Effect.evaluate
  induction c with
  | bool => rfl
  | compare op x y =>
    have left := x.agrees s (left_names (a := x.names) (b := y.names) closed)
    have right := y.agrees s (right_names (a := x.names) (b := y.names) closed)
    unfold Effect.evaluate at left right
    simp only [expr, Eval.expr, left, right, eval]
    cases op <;> rfl
  | not _ ih => simp only [expr, Eval.expr, ih closed, eval]; rfl
  | and x _ ihl ihr | or x _ ihl ihr =>
    simp only [Condition.names] at closed
    simp only [expr, Eval.expr, ihl (left_names closed), ihr (right_names closed), eval]
    cases x.eval s <;> rfl
  | branch c _ _ ihc ihy ihn =>
    simp only [Condition.names] at closed
    simp only [expr, Eval.expr, ihc (left_names (left_names closed)),
      ihy (right_names (left_names closed)), ihn (right_names closed), eval]
    cases c.eval s <;> rfl

theorem Condition.evaluates (s : Effect.Store) (c : Condition) :
    Effect.Evaluates c.names [] s c.expr (.ok (.bool (c.eval s))) :=
  Effect.evaluate_sound (c.agrees s (fun _ h => h))

-- An empty identifier cannot be spelled by a source program. It binds
-- the value received by the continuation, so await x + 1n waits on x
-- and performs addition only after resumption.
inductive Operand where
  | plain (value : Arithmetic)
  | awaited (arg after : Arithmetic)
  deriving DecidableEq

def Operand.eval (s : Effect.Store) : Operand → Int
  | .plain value => value.eval s
  | .awaited arg after => after.eval (Effect.put s [] (arg.eval s))

def Operand.lower (s : Effect.Store) (next : Int → Body) : Operand → Body
  | .plain value => next (value.eval s)
  | .awaited arg after => .awaiting (.big (arg.eval s)) fun
    | .prim (.big n) => next (after.eval (Effect.put s [] n))
    | _ => .raise (.error .typeError)

inductive Exit where
  | normal
  | returned (n : Int)
  | raised (n : Int)
  deriving DecidableEq

def Exit.completion : Exit → Generators.Exit
  | .normal => .normal
  | .returned n => .returned (.big n)
  | .raised n => .raised (.thrown (.big n))

def Exit.thenDo (e tail : Exit) : Exit :=
  match e with
  | .normal => tail
  | ended => ended

def Exit.recover (handler : Int → Exit) : Exit → Exit
  | .raised n => handler n
  | other => other

inductive Code where
  | done
  | ret (value : Operand)
  | raise (value : Operand)
  | bind (name : Ident) (value : Operand) (tail : Code)
  | branch (test : Condition) (yes no tail : Code)
  | handle (main : Code) (param : Ident) (handler tail : Code)
  | cleanup (main finalizer tail : Code)
  deriving DecidableEq

def Code.eval (s : Effect.Store) : Code → Exit
  | .done => .normal
  | .ret value => .returned (value.eval s)
  | .raise value => .raised (value.eval s)
  | .bind name value tail => tail.eval (Effect.put s name (value.eval s))
  | .branch test yes no tail =>
    (if test.eval s then yes.eval s else no.eval s).thenDo (tail.eval s)
  | .handle main param handler tail =>
    ((main.eval s).recover (fun x => handler.eval (Effect.put s param x))).thenDo (tail.eval s)
  | .cleanup main finalizer tail =>
    ((finalizer.eval s).thenDo (main.eval s)).thenDo (tail.eval s)

def Code.lower (s : Effect.Store) : Code → Body
  | .done => .done
  | .ret value => value.lower s fun n => .ret (.big n)
  | .raise value => value.lower s fun n => .raise (.thrown (.big n))
  | .bind name value tail => value.lower s fun n => tail.lower (Effect.put s name n)
  | .branch test yes no tail =>
    (if test.eval s then yes.lower s else no.lower s).followedBy (tail.lower s)
  | .handle main param handler tail =>
    ((main.lower s).tryCatch (fun
      | .thrown (.prim (.big x)) => handler.lower (Effect.put s param x)
      | other => .raise other)).followedBy (tail.lower s)
  | .cleanup main finalizer tail =>
    ((main.lower s).tryFinally (finalizer.lower s)).followedBy (tail.lower s)

-- Preserve a completion through bindExit before converting it to the
-- promise outcome. Normal completion and return are distinct here.
inductive Follows : Body → Exit → Prop where
  | finish (e : Exit) : Follows (.finish e.completion) e
  | wait {x : Int} {next : Promises.Outcome → Body}
      (later : Follows (next (.ok (.big x))) e) : Follows (.wait (.big x) next) e

variable {b c : Body} {e d : Exit}

theorem Follows.bindExit (path : Follows b e) {k : Generators.Exit → Body}
    (after : Follows (k e.completion) d) : Follows (b.bindExit k) d := by
  induction path with
  | finish => exact after
  | wait _ ih => exact .wait (ih after)

theorem Follows.followedBy (first : Follows b e) (last : Follows c d) :
    Follows (b.followedBy c) (e.thenDo d) := by
  apply first.bindExit
  cases e with
  | normal => exact last
  | returned | raised => exact .finish _

theorem Follows.tryFinally (first : Follows b e) (cleanup : Follows c d) :
    Follows (b.tryFinally c) (d.thenDo e) := by
  apply first.bindExit
  apply cleanup.bindExit
  cases d <;> exact .finish _

theorem Follows.tryCatch (first : Follows b e) {handler : Abrupt → Body} {result : Int → Exit}
    (caught : ∀ x, Follows (handler (.thrown (.big x))) (result x)) :
    Follows (b.tryCatch handler) (e.recover result) := by
  apply first.bindExit
  cases e with
  | raised x => exact caught x
  | normal | returned => exact .finish _

theorem Operand.follows (s : Effect.Store) (value : Operand) (next : Int → Body)
    (later : Follows (next (value.eval s)) e) : Follows (value.lower s next) e := by
  cases value with
  | plain => exact later
  | awaited => exact .wait later

theorem Code.follows (s : Effect.Store) (code : Code) : Follows (code.lower s) (code.eval s) := by
  induction code generalizing s with
  | done => exact .finish .normal
  | ret value => exact value.follows s _ (.finish (.returned _))
  | raise value => exact value.follows s _ (.finish (.raised _))
  | bind _ value _ ih => exact value.follows s _ (ih _)
  | branch test _ _ _ y n tail =>
    rw [lower, eval]
    split
    · exact (y s).followedBy (tail s)
    · exact (n s).followedBy (tail s)
  | handle _ param _ _ first handler tail =>
    rw [lower, eval]
    apply Follows.followedBy _ (tail s)
    apply (first s).tryCatch
    exact fun x => handler (Effect.put s param x)
  | cleanup _ _ _ first finalizer tail =>
    exact ((first s).tryFinally (finalizer s)).followedBy (tail s)

theorem Follows.pure (path : Follows b e) : ∃ n, PureRun b n (exitOutcome e.completion) := by
  induction path with
  | finish e =>
    refine ⟨0, ?_⟩
    cases e with
    | normal => exact .normal
    | returned => exact .returned _
    | raised => exact .raised _
  | wait _ ih =>
    obtain ⟨n, later⟩ := ih
    exact ⟨n+1, .wait _ _ later⟩

theorem Code.total (host : Promises.Host) (s : Effect.Store) (code : Code) :
    ∃ n t, run host (code.lower s) n {} = some (1, t) ∧
      t.world.promises 1 = some (.settled (exitOutcome (code.eval s).completion)) ∧
      t.world.jobs = [] := by
  obtain ⟨n, path⟩ := (code.follows s).pure
  exact ⟨n, pure_run host path⟩

end ECMA.AsyncFunctions
