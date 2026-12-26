import EcmaArrayMethodsPure
import AsyncCode
import ScalarIteration

/- A pipeline of pure map and filter closures followed by initialized
   reduce. The closures may capture one immutable bigint parameter. Every
   stage traverses its own array before the next one starts. The proof of
   fusion below applies only to this pure, total, index-free fragment. -/
namespace ECMA.Arrays.Methods
open Primitive
open AsyncFunctions (Arithmetic Condition)

inductive Expression where
  | arithmetic (e : Arithmetic)
  | branch (test : Condition) (yes no : Expression)
  deriving DecidableEq

def Expression.eval (s : Effect.Store) : Expression → Int
  | .arithmetic e => e.eval s
  | .branch test yes no => if test.eval s then yes.eval s else no.eval s

def Expression.names : Expression → List Ident
  | .arithmetic e => e.names
  | .branch t y n => t.names ++ y.names ++ n.names

def Expression.code : Expression → Expr
  | .arithmetic e => e.expr
  | .branch t y n => .cond t.expr y.code n.code

theorem Expression.agrees (e : Expression) (s : Effect.Store) {names : List Ident}
    (closed : e.names ⊆ names) : Effect.evaluate names [] s e.code = some (.ok (.big (e.eval s))) := by
  induction e with
  | arithmetic a => exact a.agrees s closed
  | branch t y n ihy ihn =>
    have first : t.names ++ y.names ⊆ names := (List.subset_append_left _ _).trans closed
    have guardOk := t.agrees s ((List.subset_append_left _ _).trans first)
    have yes := ihy ((List.subset_append_right _ _).trans first)
    have no := ihn ((List.subset_append_right _ _).trans closed)
    unfold Effect.evaluate at guardOk yes no ⊢
    simp only [code, Eval.expr, guardOk, yes, no, eval]
    cases t.eval s <;> rfl

theorem Expression.evaluates (e : Expression) (s : Effect.Store) :
    Effect.Evaluates e.names [] s e.code (.ok (.big (e.eval s))) :=
  Effect.evaluate_sound (e.agrees s (fun _ h => h))

inductive Stage where
  | map (item : Ident) (body : Expression)
  | filter (item : Ident) (test : Condition)
  deriving DecidableEq

def Stage.invoke (s : Effect.Store) (xs : List Int) : Stage → Trace Unit Error (List Int)
  | .map name e => Methods.map (unary fun x => e.eval (Effect.put s name x)) () xs
  | .filter name p => Methods.filter (keep fun x => p.eval (Effect.put s name x)) () xs

def Stage.emit (s : Effect.Store) (x : Int) : Stage → Option Int
  | .map name e => some (e.eval (Effect.put s name x))
  | .filter name p => if p.eval (Effect.put s name x) then some x else none

theorem Stage.executes (stage : Stage) (s : Effect.Store) (xs : List Int) :
    stage.invoke s xs =
      ⟨⟨(), .ok (xs.filterMap fun x => stage.emit s x)⟩, List.range' 0 xs.length⟩ := by
  cases stage with
  | map name e =>
    rw [invoke, map_pure, ← List.filterMap_eq_map]
    rfl
  | filter name p =>
    rw [invoke, filter_pure, ← List.filterMap_eq_filter]
    rfl

theorem Stage.bounded (stage : Stage) (s : Effect.Store) (xs ys : List Int)
    (ok : (stage.invoke s xs).result = .ok ys) :
    ys.length ≤ xs.length := by
  rw [stage.executes] at ok
  obtain rfl := Except.ok.inj ok
  exact List.length_filterMap_le _ _

def executeStages (s : Effect.Store) (xs : List Int) : List Stage → Except Error (List Int)
  | [] => .ok xs
  | stage :: rest =>
    (stage.invoke s xs).result.bind fun ys => executeStages s ys rest

def emit (s : Effect.Store) (x : Int) : List Stage → Option Int
  | [] => some x
  | stage :: rest => (stage.emit s x).bind fun y => emit s y rest

theorem stages_fuse (s : Effect.Store) (xs : List Int) (stages : List Stage) :
    executeStages s xs stages = .ok (xs.filterMap fun x => emit s x stages) := by
  induction stages generalizing xs with
  | nil => simp [executeStages, emit]
  | cons stage rest ih =>
    rw [executeStages, stage.executes]
    simp only [Except.bind, ih, List.filterMap_filterMap]
    rfl

theorem stages_length (s : Effect.Store) (xs : List Int) (stages : List Stage)
    (valid : xs.length < NativeArray.limit) :
    ∃ ys, executeStages s xs stages = .ok ys ∧ ys.length < NativeArray.limit :=
  ⟨_, stages_fuse .., Nat.lt_of_le_of_lt (List.length_filterMap_le _ _) valid⟩

structure Fold where
  acc : Ident
  item : Ident
  seed : Arithmetic
  body : Expression
  deriving DecidableEq

def Fold.step (f : Fold) (s : Effect.Store) (a x : Int) :=
  f.body.eval (Effect.put (Effect.put s f.acc a) f.item x)

def Fold.invoke (f : Fold) (s : Effect.Store) (xs : List Int) :=
  reduce (binary (f.step s)) () (f.seed.eval s) xs

def Fold.typed (f : Fold) (s : Effect.Store) (xs : List Int) :=
  Source.Scalar.iterate true (Term.ret (f.seed.eval s)) (Term.ret xs)
    (fun a x => Term.ret (f.step s a x))

theorem Fold.executes (f : Fold) (s : Effect.Store) (xs : List Int) :
    (f.invoke s xs).result = .ok (xs.foldl (f.step s) (f.seed.eval s)) ∧
      (f.typed s xs).execute = .ok (xs.foldl (f.step s) (f.seed.eval s)) := by
  constructor
  · rw [invoke, reduce_pure]
  · rw [typed, Source.Scalar.iterate_success _ _ _ _ _ _ (Term.execute_ret _) (Term.execute_ret _)]
    suffices pureFold : ∀ a, xs.foldlM (fun b x => (Term.ret (f.step s b x)).execute) a =
        Except.ok (xs.foldl (f.step s) a) from pureFold _
    induction xs with
    | nil => intro a; rfl
    | cons x rest ih =>
      intro a
      rw [List.foldlM_cons, List.foldl_cons, Term.execute_ret]
      exact ih _

theorem Fold.invoked (f : Fold) (s : Effect.Store) (xs : List Int) :
    Visits (binary (f.step s)) xs () (f.seed.eval s) 0 (f.invoke s xs) := reduce_visits ..

def close (name : Option Ident) (value : Int) : Effect.Store :=
  match name with
  | some n => Effect.put (fun _ => 0) n value
  | none => fun _ => 0

structure File where
  name : Ident
  array : Ident
  capture : Option Ident
  stages : List Stage
  body : Fold
  postArray : Ident
  postCapture : Option Ident
  result : Ident
  spec : Fold
  deriving DecidableEq

def File.execute (f : File) (xs : List Int) (c : Int) : Except Error Int :=
  let env := close f.capture c
  (executeStages env xs f.stages).bind fun ys => (f.body.invoke env ys).result

def File.output (f : File) (xs : List Int) (c : Int) := (f.execute xs c).toOption

def File.initial (f : File) (c : Int) := f.body.seed.eval (close f.capture c)

def File.step (f : File) (c a x : Int) :=
  let env := close f.capture c
  match emit env x f.stages with
  | some item => f.body.step env a item
  | none => a

def File.expectedInitial (f : File) (c : Int) := f.spec.seed.eval (close f.postCapture c)

def File.expectedStep (f : File) (c : Int) := f.spec.step (close f.postCapture c)

def File.post (f : File) (xs : List Int) (c y : Int) : Term Bool :=
  Term.bind (f.spec.typed (close f.postCapture c) xs)
    fun expected => Term.ret (strict (.big y) (.big expected))

def File.judge (f : File) (xs : List Int) (c : Int) : Bool :=
  match f.output xs c, (f.spec.invoke (close f.postCapture c) xs).result with
  | some y, .ok expected => strict (.big y) (.big expected)
  | _, _ => false

theorem File.fuses (f : File) (xs : List Int) (c : Int) :
    f.execute xs c = .ok (xs.foldl (f.step c) (f.initial c)) := by
  simp only [execute, stages_fuse, Except.bind, Fold.invoke, reduce_pure, List.foldl_filterMap]
  rfl'

theorem File.post_iff (f : File) (xs : List Int) (c y : Int) :
    (f.post xs c y).execute = .ok true ↔
      y = xs.foldl (f.expectedStep c) (f.expectedInitial c) := by
  simp only [post, Term.execute_bind, (f.spec.executes _ _).2,
    Except.bind, Term.execute_ret, Except.ok.injEq, strict, beq_iff_eq]
  rfl

theorem File.judge_iff (f : File) (xs : List Int) (c : Int) :
    f.judge xs c = true ↔ ∃ y, f.execute xs c = .ok y ∧ (f.post xs c y).execute = .ok true := by
  rw [judge, output, f.fuses, (f.spec.executes _ _).1]
  simp only [Except.toOption, strict, beq_iff_eq, Except.ok.injEq, post_iff]
  simp [expectedStep, expectedInitial]

theorem File.conforms (f : File) (initial : ∀ c, f.initial c = f.expectedInitial c)
    (step : ∀ c a x, f.step c a x = f.expectedStep c a x) (xs : List Int) (c : Int) :
    f.judge xs c = true := by
  apply (f.judge_iff xs c).mpr
  exact ⟨_, f.fuses xs c, (f.post_iff xs c _).mpr (by rw [initial, show f.step c = f.expectedStep c
    from funext (fun a => funext (step c a))])⟩

-- Give every callback body an untyped small-step derivation under the
-- saved environment extended by its own fresh parameter bindings.
def Stage.Called (s : Effect.Store) (x : Int) (result : Option Int) : Stage → Prop
  | .map name e => ∃ y, Effect.Evaluates e.names [] (Effect.put s name x) e.code (.ok (.big y)) ∧
      result = some y
  | .filter name p => ∃ b, Effect.Evaluates p.names [] (Effect.put s name x) p.expr (.ok (.bool b)) ∧
      result = if b then some x else none

theorem Stage.called (stage : Stage) (s : Effect.Store) (x : Int) :
    stage.Called s x (stage.emit s x) := by
  cases stage with
  | map n e => exact ⟨_, e.evaluates _, rfl⟩
  | filter n p => exact ⟨_, p.evaluates _, rfl⟩

theorem Fold.called (f : Fold) (s : Effect.Store) (a x : Int) :
    Effect.Evaluates f.body.names [] (Effect.put (Effect.put s f.acc a) f.item x)
      f.body.code (.ok (.big (f.step s a x))) :=
  f.body.evaluates _

theorem Fold.seed_evaluates (f : Fold) (s : Effect.Store) :
    Effect.Evaluates f.seed.names [] s f.seed.expr (.ok (.big (f.seed.eval s))) :=
  Effect.evaluate_sound (f.seed.agrees s (fun _ h => h))

def Stage.typed (s : Effect.Store) (xs : List Int) : Stage → Term (List Int)
  | .map n e => Term.mapList (fun x => Term.ret (e.eval (Effect.put s n x))) xs
  | .filter n p => Term.filterList (fun x => Term.ret (p.eval (Effect.put s n x))) xs

private theorem map_ret (f : Int → Int) (xs : List Int) :
    (Term.mapList (fun x => Term.ret (f x)) xs).execute = .ok (xs.map f) := by
  rw [Term.execute_map]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons, Term.execute_ret, ih]
    rfl

private theorem filter_ret (p : Int → Bool) (xs : List Int) :
    (Term.filterList (fun x => Term.ret (p x)) xs).execute = .ok (xs.filter p) := by
  rw [Term.execute_filter]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filterMapM_cons, Term.execute_ret, ih, List.filter_cons]
    cases p x <;> rfl

theorem Stage.typed_executes (stage : Stage) (s : Effect.Store) (xs : List Int) :
    (stage.typed s xs).execute = .ok (xs.filterMap fun x => stage.emit s x) := by
  cases stage with
  | map n e => rw [typed, map_ret, ← List.filterMap_eq_map]; rfl
  | filter n p => rw [typed, filter_ret, ← List.filterMap_eq_filter]; rfl

def typedStages (s : Effect.Store) (xs : List Int) : List Stage → Term (List Int)
  | [] => Term.ret xs
  | stage :: rest => Term.bind (stage.typed s xs) fun ys => typedStages s ys rest

theorem typedStages_fuse (s : Effect.Store) (xs : List Int) (stages : List Stage) :
    (typedStages s xs stages).execute = .ok (xs.filterMap fun x => emit s x stages) := by
  induction stages generalizing xs with
  | nil => simp [typedStages, Term.execute_ret, emit]
  | cons stage rest ih =>
    rw [typedStages, Term.execute_bind, stage.typed_executes]
    simp only [Except.bind, ih, List.filterMap_filterMap]
    rfl

def File.typed (f : File) (xs : List Int) (c : Int) : Term Int :=
  let s := close f.capture c
  Term.bind (typedStages s xs f.stages) (fun ys => f.body.typed s ys)

theorem File.typed_executes (f : File) (xs : List Int) (c : Int) :
    (f.typed xs c).execute = .ok (xs.foldl (f.step c) (f.initial c)) := by
  simp only [typed, Term.execute_bind, typedStages_fuse, Except.bind,
    (f.body.executes _ _).2, List.foldl_filterMap]
  rfl'

theorem File.agrees (f : File) (xs : List Int) (c y : Int) :
    (f.typed xs c).execute = .ok y ↔ f.execute xs c = .ok y := by
  rw [typed_executes, fuses, Except.ok.injEq, Except.ok.injEq]

end ECMA.Arrays.Methods
