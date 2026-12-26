import EcmaArrayRangeCandidates
import EcmaArrayRangePolynomial

namespace ECMA.Arrays.Sparse.RangeOps

/- Follow one coordinate backwards through a method chain. Sources
   depend only on length. A fill value depends only on the capture. -/
inductive Route where
  | source (q : Coord)
  | fill (e : Indexed.Formula)

def Route.atLength (n : Nat) (c : Int) : Route → Pick
  | .source q => .source (q.compute n)
  | .fill e => .constant (e.value c 0 0)

def Route.regular : Route → Bool
  | .source _ => true
  | .fill e => arithmetic e

def Step.route (r : Span) (q : Coord) : Step → Option Route
  | .reverse | .toReversed => some (.source q.reflect)
  | .fill e a b => do
    let hit ← Coord.within r q a.expr (stopExpr b)
    return if hit then .fill e else .source q
  | .copyWithin t a b => do
    let hit ← Coord.within r q t.expr (limitExpr t a b)
    return .source (if hit then a.expr.plus (q.minus t.expr) else q)

def traceBack (r : Span) (q : Coord) : List Step → Option Route
  | [] => some (.source q)
  | m :: rest => do
    match ← traceBack r q rest with
    | .fill e => return .fill e
    | .source p => m.route r p

variable {r : Span} {w : Mix} {n : Nat} {q : Coord} {v : Route} {m : Step} {steps : List Step}

theorem Step.route_single (m : Step) (n : Nat) (q : Coord) :
    ∃ v, m.route (.fix n) q = some v := by
  cases m <;> simp [route,Coord.single_within]

theorem traceBack_single (steps : List Step) (n : Nat) (q : Coord) :
    ∃ v, traceBack (.fix n) q steps = some v := by
  induction steps with
  | nil => exact ⟨_,rfl⟩
  | cons m rest ih =>
    obtain ⟨v,h⟩ := ih
    rw [traceBack,h]
    cases v with
    | fill => exact ⟨_,rfl⟩
    | source p => exact m.route_single n p

theorem Step.route_sound (atN : r.atPoint w n) (ok : m.arithmeticOnly = true)
    (chose : m.route r q = some v) :
    v.regular = true ∧ ∀ c, m.pick c n (q.compute n) = v.atLength n c := by
  cases m with
  | reverse | toReversed => cases chose; exact ⟨rfl, fun _ => rfl⟩
  | fill e a b =>
    obtain ⟨hit,h,f⟩ := Option.bind_eq_some_iff.mp chose
    have test := Coord.certify_within atN h
    rw [Index.expr_correct,stopExpr_correct] at test
    cases hit
    · cases f
      exact ⟨rfl, fun c => ite_eq_right (of_decide_eq_false test)⟩
    · cases f
      exact ⟨ok, fun c => ite_eq_left (of_decide_eq_true test)⟩
  | copyWithin t a b =>
    obtain ⟨hit,h,f⟩ := Option.bind_eq_some_iff.mp chose
    have test := Coord.certify_within atN h
    rw [Index.expr_correct,limitExpr_correct] at test
    cases f
    refine ⟨rfl, fun c => ?_⟩
    have dst : (range n t a b).target = t.position n := rfl
    have src : (range n t a b).source = a.position n := rfl
    cases hit
    · rw [pick,origin,dst,ite_eq_right (of_decide_eq_false test)]
      rfl
    · rw [pick,origin,dst,ite_eq_left (of_decide_eq_true test),src]
      simp [Route.atLength,Coord.compute,Index.expr_correct]

theorem traceBack_sound (atN : r.atPoint w n) (ok : steps.all Step.arithmeticOnly = true)
    (chose : traceBack r q steps = some v) :
    v.regular = true ∧ ∀ c, pickAt c n steps (q.compute n) = v.atLength n c := by
  induction steps generalizing v with
  | nil => cases chose; exact ⟨rfl, fun _ => rfl⟩
  | cons m rest ih =>
    rw [List.all_cons, Bool.and_eq_true] at ok
    obtain ⟨p,h,f⟩ := Option.bind_eq_some_iff.mp chose
    obtain ⟨prior,sound⟩ := ih ok.2 h
    cases p with
    | fill =>
      cases f
      refine ⟨prior,fun c => ?_⟩
      rw [pickAt,sound]
      rfl
    | source x =>
      obtain ⟨regular,same⟩ := Step.route_sound atN ok.1 (q := x) f
      refine ⟨regular,fun c => ?_⟩
      rw [pickAt,sound]
      exact same c

end ECMA.Arrays.Sparse.RangeOps
