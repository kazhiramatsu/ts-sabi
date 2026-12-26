import EcmaArrayFoldLaw
import EcmaArrayPolynomialDecision

namespace ECMA.Arrays.Methods

/- Compile the first update to an expression in two integer variables.
   A rejected item returns the seed exactly, with no reducer invocation.
   Bindings are interpreted with the same lexical update operation as
   the effectful runtime. -/
open AsyncFunctions (Arithmetic Condition)
open Indexed (Formula)

abbrev Env := Ident → Formula

def bindValue (env : Env) (name : Ident) (v : Formula) : Env :=
  fun key => if key = name then v else env key

def captured : Option Ident → Env
  | none => fun _ => .literal 0
  | some name => bindValue (fun _ => .literal 0) name .capture

def store (env : Env) (c x : Int) : Effect.Store := fun name => (env name).value c 0 x

def code (env : Env) : Arithmetic → Formula
  | .big n => .literal n
  | .var name => env name
  | .neg a => .neg (code env a)
  | .add a b => .add (code env a) (code env b)
  | .sub a b => .sub (code env a) (code env b)
  | .mul a b => .mul (code env a) (code env b)

def choose (env : Env) : Condition → Formula → Formula → Formula
  | .bool flag, t, e => if flag then t else e
  | .compare op l r, t, e => .branch op (code env l) (code env r) t e
  | .not p, t, e => choose env p e t
  | .and l r, t, e => choose env l (choose env r t e) e
  | .or l r, t, e => choose env l t (choose env r t e)
  | .branch p l r, t, e => choose env p (choose env l t e) (choose env r t e)

def expression (env : Env) : Expression → Formula
  | .arithmetic a => code env a
  | .branch p t e => choose env p (expression env t) (expression env e)

def pipeline (env : Env) (fold : Fold) (seed : Formula) : List Stage → Formula → Formula
  | [],item => expression (bindValue (bindValue env fold.acc seed) fold.item item) fold.body
  | .map name e :: rest,item => pipeline env fold seed rest (expression (bindValue env name item) e)
  | .filter name p :: rest,item => choose (bindValue env name item) p (pipeline env fold seed rest item) seed

def File.seed (f : File) := code (captured f.capture) f.body.seed

def File.specSeed (f : File) := code (captured f.postCapture) f.spec.seed

def File.startError (f : File) := Formula.sub f.seed f.specSeed

def File.update (f : File) := pipeline (captured f.capture) f.body f.seed f.stages .input

def File.specUpdate (f : File) := pipeline (captured f.postCapture) f.spec f.specSeed [] .input

def File.firstError (f : File) := Formula.sub f.update f.specUpdate

def File.movement (f : File) := Formula.sub f.update f.seed

theorem store_bound (env : Env) (name : Ident) (rhs : Formula) (c x : Int) :
    store (bindValue env name rhs) c x = Effect.put (store env c x) name (rhs.value c 0 x) := by
  funext key
  unfold store bindValue Effect.put
  split <;> rfl

theorem store_captured (name : Option Ident) (c x : Int) :
    store (captured name) c x = close name c := by
  cases name
  · rfl
  · rw [captured,store_bound]
    rfl

theorem code_correct (env : Env) (a : Arithmetic) (c x : Int) :
    (code env a).value c 0 x = a.eval (store env c x) := by
  induction a <;> simp_all [code,Formula.value,Arithmetic.eval,store]

theorem choose_correct (env : Env) (p : Condition) (t e : Formula) (c x : Int) :
    (choose env p t e).value c 0 x =
      if p.eval (store env c x) then t.value c 0 x else e.value c 0 x := by
  induction p generalizing t e with
  | bool flag => cases flag <;> rfl
  | compare => rw [choose,Formula.value,Condition.eval,code_correct,code_correct]
  | not q ih =>
    rw [choose,ih,Condition.eval]
    cases q.eval (store env c x) <;> rfl
  | and a b left right | or a b left right =>
    rw [choose,left,right,Condition.eval]
    cases a.eval (store env c x) <;> rfl
  | branch p a b it left right =>
    rw [choose,it,left,right,Condition.eval]
    cases p.eval (store env c x) <;> rfl

theorem expression_correct (env : Env) (expr : Expression) (c x : Int) :
    (expression env expr).value c 0 x = expr.eval (store env c x) := by
  induction expr with
  | arithmetic => exact code_correct ..
  | branch p a b left right => rw [expression,choose_correct,left,right,Expression.eval]

theorem pipeline_correct (env : Env) (fold : Fold) (seed : Formula) (stages : List Stage)
    (item : Formula) (c x : Int) :
    (pipeline env fold seed stages item).value c 0 x =
      match emit (store env c x) (item.value c 0 x) stages with
      | none => seed.value c 0 x
      | some y => fold.step (store env c x) (seed.value c 0 x) y := by
  induction stages generalizing item with
  | nil =>
    rw [pipeline,expression_correct,store_bound,store_bound]
    rfl
  | cons stage rest ih =>
    cases stage with
    | map name e =>
      rw [pipeline,ih,expression_correct,store_bound,emit,Stage.emit]
      rfl
    | filter name p =>
      rw [pipeline,choose_correct,store_bound,ih,emit,Stage.emit]
      split <;> rfl

theorem File.seed_value (f : File) (c x : Int) : f.seed.value c 0 x = f.initial c := by
  rw [seed,code_correct,store_captured]
  rfl

theorem File.specSeed_value (f : File) (c x : Int) : f.specSeed.value c 0 x = f.expectedInitial c := by
  rw [specSeed,code_correct,store_captured]
  rfl

theorem File.start_value (f : File) (c x : Int) :
    f.startError.value c 0 x = f.initial c - f.expectedInitial c := by
  rw [startError,Formula.value,seed_value,specSeed_value]

theorem File.update_value (f : File) (c x : Int) : f.update.value c 0 x = f.first c x := by
  rw [update,pipeline_correct,store_captured,Formula.value,seed_value]
  dsimp only [first,step]
  cases emit (close f.capture c) x f.stages <;> rfl

theorem File.specUpdate_value (f : File) (c x : Int) :
    f.specUpdate.value c 0 x = f.expectedFirst c x := by
  rw [specUpdate,pipeline_correct,store_captured,Formula.value,specSeed_value]
  rfl

theorem File.first_value (f : File) (c x : Int) :
    f.firstError.value c 0 x = f.first c x - f.expectedFirst c x := by
  rw [firstError,Formula.value,update_value,specUpdate_value]

theorem File.movement_value (f : File) (c x : Int) :
    f.movement.value c 0 x = f.first c x - f.initial c := by
  rw [movement,Formula.value,update_value,seed_value]

end ECMA.Arrays.Methods
