import ObjectSetter

namespace ECMA.Objects.Setter
open Source
open Locals (Affine)

structure Program where
  name : Ident
  input : Ident
  className : Ident
  field : Ident
  start : Locals.Expr
  bump : Int
  init : Locals.Expr
  actual : Locals.Expr
  update : Locals.Expr
  next : Locals.Expr
  route : Receiver.Get
  report : Option Bool
  deriving DecidableEq

def Program.args (p : Program) (x : Int) (through : Bool) : Args :=
  ⟨p.init.eval (p.actual.eval x 0) 0, p.next.eval x 0, p.start.eval x 0, p.bump,
    p.update, p.route.choice through, p.report⟩

theorem Program.lexical (p : Program) :
    resolvePrivate [⟨0, [p.field.map UInt16.ofNat]⟩] (p.field.map UInt16.ofNat) = some 0 := by
  rw [resolvePrivate_here [] (by simp)]
  simp [PrivateScope.name]

structure Observation where
  input : Int
  through : Bool
  strict : Bool
  assigned : Option Int
  accepted : Option Bool
  threw : Bool
  value : Int
  attempts : Int
  deriving DecidableEq, Repr

def Args.observe (a : Args) (x : Int) (through strict : Bool) : Observation :=
  let yes := a.report.getD true
  let threw := a.forward || (strict && !yes)
  let assigned := if strict && !threw then some a.next else none
  let accepted := if !strict && !threw then some yes else none
  ⟨x, through, strict, assigned, accepted, threw, a.final, a.count⟩

def Program.observe (p : Program) (x : Int) (through strict : Bool) :=
  (p.args x through).observe x through strict

private def read (s : Heap) (r : Ref) (k : Key) : Option Val := do
  let .ok v := (← ordinaryGet Locals.noHooks 1 r k (.ref r) s).result | none
  some v

def extract (x : Int) (through strict : Bool) (out : Finish Ref) : Option Observation := do
  let .ok r := out.result | none
  let assigned ← match ← read out.heap r assignedKey with
    | .prim .undef => some none
    | .prim (.big v) => some (some v)
    | _ => none
  let accepted ← match ← read out.heap r acceptedKey with
    | .prim .undef => some none
    | .prim (.bool b) => some (some b)
    | _ => none
  let .prim (.bool threw) ← read out.heap r threwKey | none
  let .prim (.big value) ← read out.heap r Classes.key | none
  let .prim (.big attempts) ← read out.heap r attemptsKey | none
  return ⟨x, through, strict, assigned, accepted, threw, value, attempts⟩

theorem Args.extracted (a : Args) (s : Heap) (x : Int) (through strict : Bool) :
    extract x through strict (a.outcome s strict) = some (a.observe x through strict) := by
  unfold outcome result slots status observe
  cases a.forward <;> cases a.report.getD true <;> cases strict <;> rfl'

-- The only control inputs are booleans. They can appear in logical
-- combinations in each branch of the specification.
inductive Condition where
  | lit (b : Bool)
  | through
  | strict
  | neg (e : Condition)
  | both (l r : Condition)
  | either (l r : Condition)
  deriving DecidableEq

def Condition.test (through strict : Bool) : Condition → Bool
  | .lit b => b
  | .through => through
  | .strict => strict
  | .neg e => !e.test through strict
  | .both l r => l.test through strict && r.test through strict
  | .either l r => l.test through strict || r.test through strict

inductive Choice (α : Type) where
  | constant (x : α)
  | branch (cond : Condition) (yes no : α)
  deriving DecidableEq

def Choice.atFlags (through strict : Bool) : Choice α → α
  | .constant a => a
  | .branch cond yes no => if cond.test through strict then yes else no

structure Postcondition where
  assigned : Choice (Option Locals.Expr)
  accepted : Choice (Option Bool)
  threw : Condition
  value : Choice Locals.Expr
  attempts : Locals.Expr
  deriving DecidableEq

structure File where
  program : Program
  spec : Postcondition
  deriving DecidableEq

def File.name (f : File) := f.program.name

def File.holds (f : File) (o : Observation) :=
  let s := f.spec
  let assigned := s.assigned.atFlags o.through o.strict
  o.assigned == assigned.map (fun e => e.eval o.input 0) &&
  o.accepted == s.accepted.atFlags o.through o.strict &&
  o.threw == s.threw.test o.through o.strict &&
  o.value == (s.value.atFlags o.through o.strict).eval o.input 0 &&
  o.attempts == s.attempts.eval o.input 0

def File.candidates (f : File) (x : Int) :=
  [f.program.observe x false false, f.program.observe x false true,
   f.program.observe x true false, f.program.observe x true true]

def File.counterexample (f : File) :=
  (f.candidates 0 ++ f.candidates 1).find? fun o => !f.holds o

def File.verify (f : File) := f.counterexample.isNone

private theorem argument : Affine (fun x => x) := fun _ => by simp
private theorem zero : Affine (fun _ => 0) := fun _ => by simp

private theorem numeric (e : Locals.Expr) : Affine (fun x => e.eval x 0) :=
  e.affine argument zero

theorem Program.final_affine (p : Program) (through : Bool) :
    Affine (fun x => (p.args x through).final) := by
  simp only [args, Args.final, Args.forward, Args.written]
  by_cases hg : (p.route.choice through).getD true = true <;> simp [hg]
  · exact p.init.affine (numeric p.actual) zero
  · exact p.update.affine (numeric p.next) zero

theorem Program.attempts_affine (p : Program) (through : Bool) :
    Affine (fun x => (p.args x through).count) :=
  numeric (.add p.start (.lit p.bump))

private theorem agreement {f : Int → Int} (law : Affine f) {e : Locals.Expr}
    (atZero : f 0 = e.eval 0 0) (atOne : f 1 = e.eval 1 0) (x : Int) :
    f x = e.eval x 0 := by
  rw [law x, atZero, atOne]
  exact (numeric e x).symm

private theorem optional (e : Locals.Expr) (flag : Prop) [Decidable flag]
    (expected : Option Locals.Expr)
    (atZero : (if flag then some (e.eval 0 0) else none) = expected.map (fun v => v.eval 0 0))
    (atOne : (if flag then some (e.eval 1 0) else none) = expected.map (fun v => v.eval 1 0))
    (x : Int) :
    (if flag then some (e.eval x 0) else none) = expected.map (fun v => v.eval x 0) := by
  by_cases h : flag <;> cases expected <;> simp [h] at atZero atOne ⊢
  exact agreement (numeric e) atZero atOne x

theorem File.complete (f : File) (through strict : Bool)
    (atZero : f.holds (f.program.observe 0 through strict) = true)
    (atOne : f.holds (f.program.observe 1 through strict) = true)
    (x : Int) : f.holds (f.program.observe x through strict) = true := by
  simp only [holds, Program.observe, Args.observe, Bool.and_eq_true, beq_iff_eq] at *
  exact ⟨⟨⟨⟨optional f.program.next _ _ atZero.1.1.1.1 atOne.1.1.1.1 x,
    atZero.1.1.1.2⟩, atZero.1.1.2⟩,
    agreement (f.program.final_affine through) atZero.1.2 atOne.1.2 x⟩,
    agreement (f.program.attempts_affine through) atZero.2 atOne.2 x⟩

theorem File.verify_iff (f : File) :
    f.verify = true ↔ ∀ x through strict, f.holds (f.program.observe x through strict) = true := by
  simp only [verify, counterexample, Option.isNone_iff_eq_none, List.find?_eq_none,
    Bool.not_eq_true', Bool.not_eq_false]
  constructor
  · intro ok x through strict
    cases through <;> cases strict <;>
      exact f.complete _ _ (ok _ (by simp [candidates])) (ok _ (by simp [candidates])) x
  · intro all o member
    simp only [List.mem_append, candidates, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;> exact all _ _ _

theorem File.counterexample_correct {f : File} {o : Observation}
    (hit : f.counterexample = some o) :
    o = f.program.observe o.input o.through o.strict ∧ f.holds o = false := by
  refine ⟨?_, by simpa using List.find?_some hit⟩
  have member := List.mem_of_find?_eq_some hit
  simp only [List.mem_append, candidates, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;> rfl

end ECMA.Objects.Setter
