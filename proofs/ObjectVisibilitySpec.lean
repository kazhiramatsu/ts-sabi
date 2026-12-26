import ObjectVisibility
import ObjectSetterSpec

/- The control flags choose all exceptional outcomes. Stored values
   are affine functions of the bigint input. The two-flag condition
   language is shared with the write-side checker. Its first flag
   denotes the request to prevent extensions here. -/
namespace ECMA.Objects.Visibility
open Source
open Setter (Condition Choice)

structure Program where
  name : Ident
  input : Ident
  ownValue : Locals.Expr
  inherited : Option Locals.Expr
  configurable : Bool
  policy : Policy
  deriving DecidableEq

def eval (x : Int) (e : Locals.Expr) := e.eval x 0
def Program.plan (p : Program) (x : Int) : Plan :=
  ⟨eval x p.ownValue, p.inherited.map (eval x), p.configurable, p.policy⟩

structure Observation where
  input : Int
  close : Bool
  strict : Bool
  stopped : Option Bool
  before : Option Bool
  removed : Option Bool
  after : Option Bool
  own : Bool
  extensible : Bool
  value : Option Int
  deriving DecidableEq, Repr

def Plan.observe (p : Plan) (x : Int) (close strict : Bool) : Observation :=
  let w := p.policy.close close
  let t := p.after w
  ⟨x, close, strict, p.policy.stopped close strict, status false (p.hasStatus w),
    status strict (p.deleteStatus w), status false (p.hasStatus t),
    t.own, t.extensible, p.value t⟩

def Program.observe (p : Program) (x : Int) (close strict : Bool) :=
  (p.plan x).observe x close strict

private def readField (s : Heap) (r : Ref) (k : Key) : Option Val := do
  let .ok v := (← ordinaryGet Locals.noHooks 1 r k (.ref r) s).result | none
  some v

private def asBool : Val → Option (Option Bool)
  | .prim .undef => some none
  | .prim (.bool b) => some (some b)
  | _ => none

private def asBig : Val → Option (Option Int)
  | .prim .undef => some none
  | .prim (.big n) => some (some n)
  | _ => none

private theorem readBool (b : Option Bool) : asBool (boolValue b) = some b := by cases b <;> rfl
private theorem readBig (n : Option Int) : asBig (bigValue n) = some n := by cases n <;> rfl

def extract (x : Int) (close strict : Bool) (out : Finish Ref) : Option Observation := do
  let .ok r := out.result | none
  let stopped ← asBool (← readField out.heap r stoppedKey)
  let before ← asBool (← readField out.heap r beforeKey)
  let removed ← asBool (← readField out.heap r removedKey)
  let after ← asBool (← readField out.heap r afterKey)
  let .prim (.bool own) ← readField out.heap r ownKey | none
  let .prim (.bool ext) ← readField out.heap r extensibleKey | none
  let value ← asBig (← readField out.heap r Classes.key)
  some ⟨x, close, strict, stopped, before, removed, after, own, ext, value⟩

theorem Plan.extracted (p : Plan) (s : Heap) (x : Int) (close strict : Bool) :
    extract x close strict (p.outcome s close strict) = some (p.observe x close strict) := by
  let w := p.policy.close close
  let t := p.after w
  let out := p.outcome s close strict
  have a : readField out.heap 9 stoppedKey = some (boolValue (p.policy.stopped close strict)) := by rfl'
  have b : readField out.heap 9 beforeKey = some (boolValue (status false (p.hasStatus w))) := by rfl'
  have c : readField out.heap 9 removedKey = some (boolValue (status strict (p.deleteStatus w))) := by rfl'
  have d : readField out.heap 9 afterKey = some (boolValue (status false (p.hasStatus t))) := by rfl'
  have e : readField out.heap 9 ownKey = some (.prim (.bool t.own)) := by rfl'
  have f : readField out.heap 9 extensibleKey = some (.prim (.bool t.extensible)) := by rfl'
  have g : readField out.heap 9 Classes.key = some (bigValue (p.value t)) := by rfl'
  change extract x close strict out = _
  have h : out.result = .ok 9 := rfl
  simp [extract, h, a, b, c, d, e, f, g, readBool, readBig]
  rfl

def Program.answer (p : Program) (close : Bool) :=
  if ((p.plan 0).after (p.policy.close close)).own then some p.ownValue else p.inherited

theorem Program.uniform (p : Program) (x : Int) (close strict : Bool) :
    p.observe x close strict =
      {p.observe 0 close strict with input := x, value := (p.answer close).map (eval x)} := by
  have same (w : State) : (p.plan x).hasStatus w = (p.plan 0).hasStatus w := by
    cases h : p.policy.has <;> simp [Plan.hasStatus, plan, h]
  have after (w : State) : (p.plan x).after w = (p.plan 0).after w := rfl
  simp only [observe, Plan.observe, answer, Plan.value, same, after]
  by_cases own : ((p.plan 0).after (p.policy.close close)).own = true
  · exact (by simp only [show (p.plan x).policy = p.policy from rfl,
      show (p.plan 0).policy = p.policy from rfl, own, ite_true]; rfl)
  · exact (by simp only [show (p.plan x).policy = p.policy from rfl,
      show (p.plan 0).policy = p.policy from rfl, own]; rfl)

structure Postcondition where
  stopped : Choice (Option Bool)
  before : Choice (Option Bool)
  removed : Choice (Option Bool)
  after : Choice (Option Bool)
  own : Condition
  extensible : Condition
  value : Choice (Option Locals.Expr)
  deriving DecidableEq

structure File where
  program : Program
  spec : Postcondition
  deriving DecidableEq

def File.name (f : File) := f.program.name

def File.holds (f : File) (o : Observation) :=
  o.stopped == f.spec.stopped.atFlags o.close o.strict &&
  o.before == f.spec.before.atFlags o.close o.strict &&
  o.removed == f.spec.removed.atFlags o.close o.strict &&
  o.after == f.spec.after.atFlags o.close o.strict &&
  o.own == f.spec.own.test o.close o.strict &&
  o.extensible == f.spec.extensible.test o.close o.strict &&
  o.value == (f.spec.value.atFlags o.close o.strict).map (eval o.input)

def File.candidates (f : File) (x : Int) :=
  [f.program.observe x false false, f.program.observe x false true,
   f.program.observe x true false, f.program.observe x true true]

def File.counterexample (f : File) :=
  (f.candidates 0 ++ f.candidates 1).find? fun o => !f.holds o

def File.verify (f : File) := f.counterexample.isNone

private theorem numeric (e : Locals.Expr) : Locals.Affine (fun x => eval x e) :=
  e.affine (f := fun x => x) (g := fun _ => 0) (fun _ => by simp) (fun _ => by simp)

private theorem optional (a b : Option Locals.Expr)
    (atZero : a.map (eval 0) = b.map (eval 0))
    (atOne : a.map (eval 1) = b.map (eval 1)) (x : Int) :
    a.map (eval x) = b.map (eval x) := by
  cases a with
  | none => cases b <;> simp_all
  | some l =>
    cases b with
    | none => contradiction
    | some r =>
      simp at atZero atOne ⊢
      have left := numeric l x
      have right := numeric r x
      dsimp only at left right
      rw [left, right, atZero, atOne]

theorem File.complete (f : File) (close strict : Bool)
    (atZero : f.holds (f.program.observe 0 close strict) = true)
    (atOne : f.holds (f.program.observe 1 close strict) = true)
    (x : Int) : f.holds (f.program.observe x close strict) = true := by
  rw [f.program.uniform 0] at atZero
  rw [f.program.uniform 1] at atOne
  rw [f.program.uniform x]
  simp only [holds, Bool.and_eq_true, beq_iff_eq] at *
  exact ⟨atZero.1, optional _ _ atZero.2 atOne.2 x⟩

theorem File.verify_iff (f : File) :
    f.verify = true ↔ ∀ x close strict, f.holds (f.program.observe x close strict) = true := by
  simp only [verify, counterexample, Option.isNone_iff_eq_none, List.find?_eq_none,
    Bool.not_eq_true', Bool.not_eq_false]
  constructor
  · intro ok x close strict
    cases close <;> cases strict <;>
      exact f.complete _ _ (ok _ (by simp [candidates])) (ok _ (by simp [candidates])) x
  · intro all o member
    simp only [List.mem_append, candidates, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;> exact all _ _ _

theorem File.counterexample_correct {f : File} {o : Observation}
    (hit : f.counterexample = some o) :
    o = f.program.observe o.input o.close o.strict ∧ f.holds o = false := by
  refine ⟨?_, by simpa using List.find?_some hit⟩
  have member := List.mem_of_find?_eq_some hit
  simp only [List.mem_append, candidates, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;> rfl

end ECMA.Objects.Visibility
