/- M0. BigInt expressions with one input. No JavaScript parser or heap.
   Rules model left-to-right evaluation, truthiness and abrupt completion.
   ECMA-262 (2025) §§ 6.1.6.2.5, 7.1.2 and 13.13. -/
namespace JsSeed

inductive Expr where
  | input
  | lit (x : Int)
  | andThen (a b : Expr)
  | divide (a b : Expr)

inductive Outcome where
  | value (x : Int)
  | rangeError
  deriving DecidableEq, Repr

-- Specification. There is no evaluator or step counter in this judgement.
inductive Eval (x : Int) : Expr → Outcome → Prop where
  | input : Eval x .input (.value x)
  | lit : Eval x (.lit i) (.value i)
  | andFail : Eval x a .rangeError → Eval x (.andThen a b) .rangeError
  | skip : Eval x a (.value 0) → Eval x (.andThen a b) (.value 0)
  | proceed : Eval x a (.value i) → i ≠ 0 → Eval x b r → Eval x (.andThen a b) r
  | leftFail : Eval x a .rangeError → Eval x (.divide a b) .rangeError
  | rightFail : Eval x a (.value i) → Eval x b .rangeError → Eval x (.divide a b) .rangeError
  | zero : Eval x a (.value i) → Eval x b (.value 0) → Eval x (.divide a b) .rangeError
  | quotient : Eval x a (.value i) → Eval x b (.value j) → j ≠ 0 →
      Eval x (.divide a b) (.value (Int.tdiv i j))

-- Int.tdiv truncates toward zero. JavaScript throws before division by zero.
def run (x : Int) : Expr → Outcome
  | .input => .value x
  | .lit i => .value i
  | .andThen a b => match run x a with
    | .rangeError => .rangeError
    | .value i => if i = 0 then .value 0 else run x b
  | .divide a b => match run x a with
    | .rangeError => .rangeError
    | .value i => match run x b with
      | .rangeError => .rangeError
      | .value j => if j = 0 then .rangeError else .value (Int.tdiv i j)

theorem sound (x : Int) (e : Expr) : Eval x e (run x e) := by
  induction e with
  | input => exact .input
  | lit => exact .lit
  | andThen a b ha hb =>
    simp only [run]
    cases h : run x a with
    | rangeError => exact .andFail (h ▸ ha)
    | value i =>
      rw [h] at ha
      simp only
      split
      next hz => subst i; exact .skip ha
      next hn => exact .proceed ha hn hb
  | divide a b ha hb =>
    simp only [run]
    cases h : run x a with
    | rangeError => exact .leftFail (h ▸ ha)
    | value i =>
      rw [h] at ha
      cases k : run x b with
      | rangeError => exact .rightFail ha (k ▸ hb)
      | value j =>
        rw [k] at hb
        simp only
        split
        next hz => subst j; exact .zero ha hb
        next hn => exact .quotient ha hb hn

theorem complete {x : Int} {e : Expr} {r : Outcome} (h : Eval x e r) :
    run x e = r := by
  induction h <;> simp_all [run]

theorem deterministic {x : Int} {e : Expr} {r s : Outcome}
    (hr : Eval x e r) (hs : Eval x e s) : r = s :=
  (complete hr).symm.trans (complete hs)

def guarded := Expr.andThen .input (.divide (.lit 42) .input)
def eager := Expr.divide (.lit 42) .input
def expected (x : Int) := if x = 0 then (0 : Int) else Int.tdiv 42 x

-- Existence, including at x = 0. Determinism rules out a second result.
theorem guarded_ok (x : Int) : Eval x guarded (.value (expected x)) := by
  by_cases h : x = 0
  · subst x; exact .skip .input
  · rw [expected, ite_eq_right h]
    exact .proceed .input h (.quotient (.lit) .input h)

theorem eager_witness : Eval 0 eager .rangeError := .zero .lit .input

theorem eager_refuted : ¬ (∀ x : Int, Eval x eager (.value (expected x))) := by
  intro ok
  exact Outcome.noConfusion (deterministic eager_witness (ok 0))

end JsSeed
