import AsyncArrayFindRun
import EcmaArraySearchTyped
import EcmaArrayMethodsPipeline

/- Relate the source's postcondition to Array.prototype.find. Indexed
   callback evaluation stops at the first match. Only its undefined
   sentinel can select the fallback because every input is a bigint. -/
namespace ECMA.AsyncArrayFind
open Arrays.Methods (Argument Trace typedPredicate find find_typed call scan close)
open AsyncFunctions (Condition Arithmetic)

def predicate (test : Int → Bool) (arg : Argument Int) : Term Bool := Term.ret (test arg.item)

theorem scan_result (test : Int → Bool) (xs : List Int) (entries : List (Int × Nat)) :
    (scan true (typedPredicate (predicate test)) xs () entries).result.map (Option.map Prod.fst) =
      .ok ((entries.map Prod.fst).find? test) := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨x,i⟩ := entry
    rw [scan,List.map_cons,List.find?_cons]
    have called : typedPredicate (predicate test) () (call xs i x) = ⟨(),.ok (.bool (test x))⟩ := rfl
    rw [called]
    cases test x
    · exact ih
    · rfl

theorem find_result (test : Int → Bool) (xs : List Int) :
    (find false (typedPredicate (predicate test)) () xs).result = .ok (xs.find? test) := by
  have searched := scan_result test xs xs.zipIdx
  rw [List.zipIdx_map_fst] at searched
  exact searched

structure Query where
  item : Ident
  condition : Condition
  fallback : Arithmetic
  deriving DecidableEq

def Query.test (q : Query) (name : Option Ident) (c x : Int) :=
  q.condition.eval (Effect.put (close name c) q.item x)

def Query.seed (q : Query) (name : Option Ident) (c : Int) :=
  q.fallback.eval (close name c)

theorem Query.called (q : Query) (name : Option Ident) (c x : Int) :
    Effect.Evaluates q.condition.names [] (Effect.put (close name c) q.item x)
      q.condition.expr (.ok (.bool (q.test name c x))) :=
  q.condition.evaluates _

theorem Query.default_evaluates (q : Query) (name : Option Ident) (c : Int) :
    Effect.Evaluates q.fallback.names [] (close name c)
      q.fallback.expr (.ok (.big (q.seed name c))) :=
  Effect.evaluate_sound (q.fallback.agrees _ (fun _ h => h))

def Query.select (q : Query) (name : Option Ident) (xs : List Int) (c : Int) :=
  output xs (q.test name c) (q.seed name c)

def Query.typed (q : Query) (name : Option Ident) (xs : List Int) (c : Int) : Term Int :=
  Term.unary (Term.findIndexed (fun x i => predicate (q.test name c) (call xs i x)) xs)
    (fun hit => hit.getD (q.seed name c))

def Query.search (q : Query) (name : Option Ident) (xs : List Int) (c : Int) :=
  (find false (typedPredicate (predicate (q.test name c))) () xs).map
    (fun hit => hit.getD (q.seed name c))

theorem Query.searched (q : Query) (name : Option Ident) (xs : List Int) (c : Int) :
    (q.search name xs c).result = .ok (q.select name xs c) := by
  rw [search,Trace.map]
  simp only [find_result]
  rfl

theorem Query.typed_executes (q : Query) (name : Option Ident) (xs : List Int) (c : Int) :
    (q.typed name xs c).execute = .ok (q.select name xs c) := by
  rw [typed,Term.execute_unary,← find_typed,find_result]
  rfl

structure File where
  name : Ident
  array : Ident
  capture : Option Ident
  localName : Option Ident
  body : Query
  postArray : Ident
  postCapture : Option Ident
  result : Ident
  spec : Query
  deriving DecidableEq

def File.mode (f : File) : ExitMode := if f.localName.isSome then .viaBreak else .viaReturn
def File.test (f : File) := f.body.test f.capture
def File.initial (f : File) := f.body.seed f.capture
def File.typed (f : File) := f.body.typed f.capture
def File.returned (f : File) := f.body.select f.capture
def File.wanted (f : File) := f.spec.select f.postCapture
def File.output (f : File) (xs : List Int) (c : Int) :=
  (f.body.search f.capture xs c).result.toOption

def File.post (f : File) (xs : List Int) (c y : Int) : Term Bool :=
  Term.unary (f.spec.typed f.postCapture xs c) (fun expected => strict (.big y) (.big expected))

def File.judge (f : File) (xs : List Int) (c : Int) : Bool :=
  f.returned xs c == f.wanted xs c

theorem File.post_executes (f : File) (xs : List Int) (c y : Int) :
    (f.post xs c y).execute = .ok (y == f.wanted xs c) := by
  rw [post,Term.execute_unary,Query.typed_executes]
  rfl

theorem File.asyncExec (f : File) (xs : List Int) (c y : Int) :
    Execution xs f.mode (f.test c) (f.initial c) y ↔ y = f.returned xs c :=
  execution_iff

theorem File.judge_iff (f : File) (xs : List Int) (c : Int) :
    f.judge xs c = true ↔ ∃ y, Execution xs f.mode (f.test c) (f.initial c) y ∧
      (f.typed xs c).execute = .ok y ∧ (f.post xs c y).execute = .ok true := by
  simp only [asyncExec,exists_eq_left,typed,Query.typed_executes,post_executes,
    Except.ok.injEq,judge,returned,eq_self,true_and]

end ECMA.AsyncArrayFind
