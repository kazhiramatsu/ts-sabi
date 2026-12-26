import ScalarSyntax

/- The step language is an expression without binders. Mark each recursive
   call with the previous term. Replacing these markers by the precise
   predecessor call must recover the entire original step. -/
namespace Source.Scalar

def rewrite (subst : Expr → Option Expr) (e : Expr) : Option Expr := do
  if let some x := subst e then return x
  match e with
  | .bind .. | .callback .. | .iterate .. | .search .. | .switchOn .. => none
  | .object props => some (.object (← rewrite subst props))
  | .property name x => some (.property name (← rewrite subst x))
  | .array args => some (.array (← rewrite subst args))
  | .spread value => some (.spread (← rewrite subst value))
  | .neg x => some (.neg (← rewrite subst x))
  | .bitNot x => some (.bitNot (← rewrite subst x))
  | .not x => some (.not (← rewrite subst x))
  | .typeOf x => some (.typeOf (← rewrite subst x))
  | .typeIs b tag x => some (.typeIs b tag (← rewrite subst x))
  | .returned k x => some (.returned k (← rewrite subst x))
  | .grouped x => some (.grouped (← rewrite subst x))
  | .field x name => some (.field (← rewrite subst x) name)
  | .call target args => some (.call (← rewrite subst target) (← rewrite subst args))
  | .argsCons x rest => some (.argsCons (← rewrite subst x) (← rewrite subst rest))
  | .access x i => some (.access (← rewrite subst x) (← rewrite subst i))
  | .binary op a b => some (.binary op (← rewrite subst a) (← rewrite subst b))
  | .branch c t e => some (.branch (← rewrite subst c) (← rewrite subst t) (← rewrite subst e))
  | x => some x

def predecessor (self param : List Nat) : Expr :=
  .call (.var self) (.argsCons (.binary .sub (.var param) (.big 1)) .argsNil)

def expandPrevious (self param : List Nat) : Expr → Option Expr :=
  rewrite fun e =>
    if e = .var self then some (predecessor self param) else none

def stepOf (self param : List Nat) (step : Expr) : Option Expr := do
  let body ← rewrite (fun e =>
    if e = predecessor self param then some (.var self) else none) step
  guard (body ≠ step ∧ expandPrevious self param body = some step)
  some body

theorem step_recovers {self param : List Nat} {step body : Expr}
    (h : stepOf self param step = some body) :
    body ≠ step ∧ expandPrevious self param body = some step := by
  obtain ⟨e, _, h⟩ := Option.bind_eq_some_iff.mp h
  by_cases ok : e ≠ step ∧ expandPrevious self param e = some step
  · have : e = body := by simpa [ok.1, ok.2, guard] using h
    exact this ▸ ok
  · simp only [guard, ok] at h
    cases h

end Source.Scalar
