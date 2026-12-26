import Overload
import EcmaEvaluate
import EcmaPurity

/- Read the machine expression as a symbolic result for each observation
   of a unary parameter. The symbol "argument" preserves the original value,
   including NaN, signed zero, arbitrary text and symbol identity. Reading
   both alternatives of a conditional also checks code in dead branches.
   Soundness below is with respect to the independent ECMA small steps. -/
namespace ECMA.Overloads.Machine
open ECMA.Assertions (Input)
open Primitive (Value)
open Source.Scalar (Binary)

def value (v : Value) : Returned → Value
  | .argument => v
  | .text s => .str s
  | .big n => .big n
  | .bool b => .bool b
  | .null => .null
  | .undef => .undef
  | .zero => .num (.ord 0)
  | .one => .num (.ord 4607182418800017408)

theorem value_exact (v : Value) (r : Returned) :
    Input.prim (value v r) = r.value (.prim v) := by cases r <;> rfl

private theorem truth (v : Value) (r : Returned) :
    (r.value (.prim v)).truth = truthy (value v r) := by rw [← value_exact]; rfl

private theorem missing (v : Value) (r : Returned) :
    (r.value (.prim v)).missing .either = (value v r).nullish := by rw [← value_exact]; rfl

private theorem stable_truth (v : Input) (r : Returned) :
    (r.value v.sample.value).truth = (r.value v).truth := by
  cases r <;> first | rfl | exact v.sample_truth

private theorem stable_missing (v : Input) (r : Returned) :
    (r.value v.sample.value).missing .either = (r.value v).missing .either := by
  cases r <;> first | rfl | exact v.sample_missing .either

private def literal : Value → Option Returned
  | .str s => some (.text s)
  | .bool b => some (.bool b)
  | .big n => some (.big n)
  | .num n =>
    if n = .ord 0 then some .zero
    else if n = .ord 4607182418800017408 then some .one
    else none
  | .null => some .null
  | .undef => some .undef
  | .sym _ => none

private theorem literal_sound {x : Value} {r : Returned}
    (hit : literal x = some r) (v : Value) : x = value v r := by
  cases x with
  | num n =>
    simp only [literal] at hit
    split at hit
    · cases hit; subst n; rfl
    · split at hit
      · cases hit; subst n; rfl
      · contradiction
  | _ => cases hit <;> rfl

private def one (v : Input) : Unary → Returned → Option Returned
  | .typeOf, .argument => some (Answer.typeof.run v)
  | .not, r => some (.bool (!(r.value v).truth))
  | .neg, .big n => some (.big (-n))
  | _, _ => none

private theorem one_stable (v : Input) (op : Unary) (r : Returned) :
    one v.sample.value op r = one v op r := by
  cases op with
  | typeOf => cases r <;> first | rfl | exact congrArg some (Answer.typeof.stable v)
  | not => simp only [one, stable_truth]
  | neg => cases r <;> rfl
  | _ => rfl

private theorem one_sound {v : Value} {op : Unary} {x r : Returned}
    (hit : one (.prim v) op x = some r) :
    unary op (value v x) = some (.ok (value v r)) := by
  cases op with
  | typeOf | neg => cases x <;> cases hit <;> rfl
  | not => cases hit; simp only [unary, value, truth]
  | _ => cases hit

-- Comparisons are restricted to observations available to a predicate.
-- Either operand order is allowed. No coercion of text or numbers occurs.
private def comparison (loose : Bool) : Returned → Returned → Option Primitive.Expr
  | .argument, .null | .null, .argument => some (.missing (if loose then .either else .null))
  | .argument, .undef | .undef, .argument => some (.missing (if loose then .either else .undef))
  | .text a, .text b => some (.lit (a == b))
  | _, _ => none

private def compare (v : Input) (l r : Returned) (loose negate : Bool) : Option Returned :=
  (comparison loose l r).map fun test =>
    .bool (if negate then !Assertions.evaluate v test else Assertions.evaluate v test)

private theorem compare_stable (v : Input) (l r : Returned) (loose negate : Bool) :
    compare v.sample.value l r loose negate = compare v l r loose negate := by
  unfold compare
  simp only [Assertions.evaluate_stable]

private def equality (loose negate : Bool) : Binary :=
  if loose then (if negate then .looseNe else .looseEq)
  else (if negate then .ne else .eq)

private theorem compare_sound {v : Value} {l r out : Returned} {loose negate : Bool}
    (hit : compare (.prim v) l r loose negate = some out) :
    binary (equality loose negate) (value v l) (value v r) = some (.ok (value v out)) := by
  obtain ⟨test, seen, rfl⟩ := Option.map_eq_some_iff.mp hit
  cases l <;> cases r <;> cases seen
  all_goals first
    | (cases loose <;> cases negate <;> rfl)
    | (cases v <;> cases loose <;> cases negate <;> rfl)

private def two (v : Input) (l r : Returned) : Binary → Option Returned
  | .eq => compare v l r false false
  | .ne => compare v l r false true
  | .looseEq => compare v l r true false
  | .looseNe => compare v l r true true
  | .andOp => some (if (l.value v).truth then r else l)
  | .orOp => some (if (l.value v).truth then l else r)
  | .coalesce => some (if (l.value v).missing .either then r else l)
  | _ => none

private theorem two_stable (v : Input) (l r : Returned) (op : Binary) :
    two v.sample.value l r op = two v l r op := by
  cases op <;> simp only [two, compare_stable, stable_truth, stable_missing]

private theorem two_sound {v : Value} {l r out : Returned} {op : Binary}
    (hit : two (.prim v) l r op = some out) :
    Eval.right op (value v l) (some (.ok (value v r))) =
      some (.ok (value v out)) := by
  cases op with
  | eq => exact compare_sound (loose := false) (negate := false) hit
  | ne => exact compare_sound (loose := false) (negate := true) hit
  | looseEq => exact compare_sound (loose := true) (negate := false) hit
  | looseNe => exact compare_sound (loose := true) (negate := true) hit
  | andOp | orOp =>
    simp only [two, truth, Option.some.injEq] at hit
    subst out
    cases h : truthy (value v l) <;> simp [Eval.right, short, h]
  | coalesce =>
    simp only [two, missing, Option.some.injEq] at hit
    subst out
    cases h : value v l <;> simp [Eval.right, short, h, Primitive.Value.nullish]
  | _ => cases hit

def analyze (x : Ident) (v : Input) : Expr → Option Returned
  | .lit a => literal a
  | .var y => if x == y then some .argument else none
  | .una op a => do one v op (← analyze x v a)
  | .bin op a b => do two v (← analyze x v a) (← analyze x v b) op
  | .cond c a b => do
    let test ← analyze x v c
    let yes ← analyze x v a
    let no ← analyze x v b
    return if (test.value v).truth then yes else no
  | .bind .. | .prim .. | .call .. => none

theorem stable (x : Ident) (v : Input) (e : Expr) :
    analyze x v.sample.value e = analyze x v e := by
  cases e with
  | una op a => simp only [analyze, stable x v a, one_stable]
  | bin op a b => simp only [analyze, stable x v a, stable x v b, two_stable]
  | cond c a b => simp only [analyze, stable x v c, stable x v a, stable x v b, stable_truth]
  | _ => rfl

private theorem hygienic {x : Ident} {v : Input} {r : Returned} (e : Expr)
    (ok : analyze x v e = some r) : Scope.check [x] e = true ∧ Purity.check e = true := by
  cases e with
  | lit => exact ⟨rfl, rfl⟩
  | var y =>
    simp [analyze] at ok
    rw [← ok.1]
    simp [Scope.check, Purity.check]
  | una op a =>
    obtain ⟨_, seen, _⟩ := Option.bind_eq_some_iff.mp ok
    exact hygienic a seen
  | bin op a b =>
    obtain ⟨_, first, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, second, _⟩ := Option.bind_eq_some_iff.mp rest
    simp [Scope.check, Purity.check, (hygienic a first).1, (hygienic a first).2,
      (hygienic b second).1, (hygienic b second).2]
  | cond c a b =>
    obtain ⟨_, test, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, first, tail⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_, second, _⟩ := Option.bind_eq_some_iff.mp tail
    simp [Scope.check, Purity.check, (hygienic c test).1, (hygienic c test).2,
      (hygienic a first).1, (hygienic a first).2, (hygienic b second).1, (hygienic b second).2]
  | _ => cases ok

theorem sound {x : Ident} {v : Value} {r : Returned} {ρ : Env}
    (p : Program) (h : Eval.Handler) (bound : ρ.locals.lookup x = some v) (e : Expr)
    (ok : analyze x (.prim v) e = some r) :
    Eval.expr p h ρ e = some (.ok (value v r)) := by
  cases e with
  | lit a => exact congrArg (fun n => some (.ok n : Completion)) (literal_sound ok v)
  | var y =>
    simp [analyze] at ok
    obtain ⟨rfl, rfl⟩ := ok
    simp [Eval.expr, bound, value]
  | una op a =>
    obtain ⟨_, seen, done⟩ := Option.bind_eq_some_iff.mp ok
    rw [Eval.expr, sound p h bound a seen]
    exact one_sound done
  | bin op a b =>
    obtain ⟨_, first, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, second, done⟩ := Option.bind_eq_some_iff.mp rest
    rw [Eval.expr, sound p h bound a first, sound p h bound b second]
    exact two_sound done
  | cond c a b =>
    obtain ⟨test, guard, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨yes, first, tail⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨no, second, done⟩ := Option.bind_eq_some_iff.mp tail
    obtain rfl := Option.some.inj done
    rw [Eval.expr, sound p h bound c guard, sound p h bound a first, sound p h bound b second]
    simp only [Eval.seq, truth]
    split <;> rfl
  | _ => cases ok

def accepts (s : Script) (f : Proc) : Bool :=
  f.file == [] && f.exported && f.name == s.name && f.params == [s.input] &&
    Assertions.samples.all fun tag =>
      analyze s.input tag.value f.body == some (s.body.run tag.value)

variable {s : Script} {f : Proc}

theorem accepts_info (ok : accepts s f = true) :
    f.file = [] ∧ f.exported = true ∧ f.name = s.name ∧ f.params = [s.input] ∧
    ∀ v, analyze s.input v f.body = some (s.body.run v) := by
  simp only [accepts, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨file, pub⟩, name⟩, params⟩, body⟩ := ok
  refine ⟨file, pub, name, params, fun v => ?_⟩
  have h := body v.sample v.sample.mem
  rwa [stable, Body.stable] at h

theorem accepts_scope (ok : accepts s f = true) :
    (f.params.Nodup ∧ Scope.check f.params f.body = true) ∧ Purity.check f.body = true := by
  obtain ⟨_, _, _, params, eval⟩ := accepts_info ok
  obtain ⟨scope, iso⟩ := hygienic f.body (eval (.prim .undef))
  rw [params]
  exact ⟨⟨by simp, scope⟩, iso⟩

def result (s : Script) (v : Value) := value v (s.body.run (.prim v))

theorem result_exact (s : Script) (v : Value) :
    Input.prim (result s v) = s.execute (.prim v) :=
  value_exact _ _

theorem accepts_eval (ok : accepts s f = true) (p : Program) (v : Value) :
    Eval.eval p 1 f [v] = some (.ok (result s v)) := by
  obtain ⟨_, _, _, params, eval⟩ := accepts_info ok
  have lookup : (f.enter [v]).locals.lookup s.input = some v := by
    simp [Proc.enter, params, parameters]
  exact sound p (Eval.eval p 0) lookup f.body (eval (.prim v))

theorem accepts_red (ok : accepts s f = true) (p : Program) (v : Value) :
    Red p (start f [v]) (.ok (result s v)) := Eval.red (accepts_eval ok p v)

end ECMA.Overloads.Machine
