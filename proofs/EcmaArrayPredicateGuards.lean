import EcmaArrayPredicateArithmetic

namespace ECMA.Arrays.Threshold

/- Arbitrary Boolean combinations and ternary conditionals are kept in
   their original control flow. The decision procedure only needs the
   signs of the arithmetic differences appearing in them. -/
open AsyncFunctions (Arithmetic Condition)
open Methods

def guards (env : Ident → Rule) : Condition → Option (List Rule)
  | .bool _ => some []
  | .compare _ a b => do return [(← compile env a).diff (← compile env b)]
  | .not q => guards env q
  | .and l r | .or l r => do return (← guards env l) ++ (← guards env r)
  | .branch q l r => do return ((← guards env q) ++ (← guards env l)) ++ (← guards env r)

def closure (name : Option Ident) (item : Ident) (key : Ident) :=
  if key = item then Rule.item
  else if some key = name then Rule.capture else Rule.constant 0

variable {c x d y : Int} {left right rules : List Rule} {env : Ident → Rule} {s t : Effect.Store}

theorem Equivalent.append (eq : Equivalent (left ++ right) c x d y) :
    Equivalent left c x d y ∧ Equivalent right c x d y :=
  ⟨fun p mem => eq p (List.mem_append_left _ mem),fun p mem => eq p (List.mem_append_right _ mem)⟩

theorem guards_correct (a : Realizes env s c x) (b : Realizes env t d y)
    (cond : Condition) (ok : guards env cond = some rules)
    (eq : Equivalent rules c x d y) : cond.eval s = cond.eval t := by
  induction cond generalizing rules with
  | bool => rfl
  | compare op l r =>
    obtain ⟨u,hu,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨v,hv,ret⟩ := Option.bind_eq_some_iff.mp rest
    cases ret
    have same := eq (u.diff v) (by simp)
    rw [Rule.eval_diff,Rule.eval_diff,compile_correct a l hu,compile_correct a r hv,
      compile_correct b l hu,compile_correct b r hv] at same
    exact same.compare op
  | not q ih => rw [Condition.eval,Condition.eval,ih ok eq]
  | and l r il ir | or l r il ir =>
    obtain ⟨u,hu,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨v,hv,ret⟩ := Option.bind_eq_some_iff.mp rest
    cases ret
    rw [Condition.eval,Condition.eval,il hu eq.append.1,ir hv eq.append.2]
  | branch q l r iq il ir =>
    obtain ⟨g,hg,afterGuard⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨u,hu,rest⟩ := Option.bind_eq_some_iff.mp afterGuard
    obtain ⟨v,hv,ret⟩ := Option.bind_eq_some_iff.mp rest
    cases ret
    rw [Condition.eval,Condition.eval,iq hg eq.append.1.append.1,
      il hu eq.append.1.append.2,ir hv eq.append.2]

theorem closure_correct (name : Option Ident) (item : Ident) (c x : Int) :
    Realizes (closure name item) (Effect.put (close name c) item x) c x := by
  intro key
  cases name with
  | none =>
    by_cases hit : key = item <;> simp [closure,Effect.put,close,hit,Rule.eval_constant,Rule.eval_item]
  | some capture =>
    simp only [closure,Effect.put,close,Option.some.injEq]
    split
    · exact Rule.eval_item ..
    · split
      · exact Rule.eval_capture ..
      · exact Rule.eval_constant ..

end ECMA.Arrays.Threshold
