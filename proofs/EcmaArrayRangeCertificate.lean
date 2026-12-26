import EcmaArrayRangeRoute

namespace ECMA.Arrays.Sparse.RangeOps

/- A successful interval certificate gives equality for all captures
   and all indices at every length in the interval. A singleton
   certificate succeeds whenever those equalities hold. -/
def Route.agree (r : Span) : Route → Route → Bool
  | .source x, .source y =>
    match x.span r, y.span r with
    | some s, some t => decide (s = t)
    | _, _ => false
  | .fill e, .fill d => Polynomial.same (coefficients e) (coefficients d)
  | _, _ => false

def File.coordinate (f : File) (r : Span) (q : Coord) : Bool :=
  match Coord.strict r q .size with
  | none => false
  | some false => true
  | some true =>
    match traceBack r q f.edit.steps, traceBack r q f.spec.steps with
    | some v, some u => v.agree r u
    | _, _ => false

def File.certificate (f : File) (r : Span) := f.candidates.all (f.coordinate r)

def File.sameAt (f : File) (n : Nat) :=
  ∀ (c : Int) (i : Nat), i < n → f.pick c n i = f.expect c n i

variable {f : File} {r : Span} {w : Mix} {n : Nat} {q : Coord} {u v : Route}

theorem Route.agree_sound (atN : r.atPoint w n) (left : v.regular = true)
    (right : u.regular = true) (same : v.agree r u = true) :
    ∀ c, v.atLength n c = u.atLength n c := by
  intro c
  cases v <;> cases u <;> try contradiction
  case source.source x y =>
    rw [agree] at same
    split at same
    next s t hs ht =>
      have eq := of_decide_eq_true same
      subst t
      rw [atLength,atLength,(Coord.certify atN x hs).unique (Coord.certify atN y ht)]
    contradiction
  case fill.fill e d =>
    rw [atLength, atLength, ← polynomial_value e left c, ← polynomial_value d right c,
      (Polynomial.same_iff _ _).mp same c]

theorem Route.agree_single (left : v.regular = true) (right : u.regular = true)
    (all : ∀ c, v.atLength n c = u.atLength n c) : v.agree (.fix n) u = true := by
  have sample := all 0
  cases v <;> cases u <;> try contradiction
  case source.source x y =>
    have eq := Pick.source.inj sample
    simp [agree,Coord.single,eq]
  case fill.fill e d =>
    apply (Polynomial.same_iff _ _).mpr
    intro c
    rw [polynomial_value e left c,polynomial_value d right c]
    exact Pick.constant.inj (all c)

theorem File.coordinate_sound (ok : f.arithmeticOnly = true)
    (atN : r.atPoint w n) (good : f.coordinate r q = true) (inside : q.compute n < n) :
    ∀ c, f.pick c n (q.compute n) = f.expect c n (q.compute n) := by
  rw [arithmeticOnly,Bool.and_eq_true] at ok
  unfold coordinate at good
  split at good
  · contradiction
  next h => exact False.elim ((of_decide_eq_false (Coord.certify_strict atN h)) inside)
  next =>
    split at good
    next v u hv hu =>
      obtain ⟨left,lv⟩ := traceBack_sound atN ok.1 hv
      obtain ⟨right,rv⟩ := traceBack_sound atN ok.2 hu
      intro c
      exact (lv c).trans ((Route.agree_sound atN left right good c).trans (rv c).symm)
    contradiction

theorem File.certificate_sound (ok : f.arithmeticOnly = true) (good : f.certificate r = true)
    (lo : r.lo ≤ n) (hi : n ≤ r.hi) : f.sameAt n := by
  obtain ⟨w,atN⟩ := Span.interpolate _ _ _ lo hi
  intro c
  apply (f.points_iff c n).mpr
  intro i mem
  rw [← f.candidates_correct n] at mem
  obtain ⟨p,h,rfl⟩ := List.mem_map.mp mem
  exact fun inside => File.coordinate_sound ok atN (List.all_eq_true.mp good p h) inside c

theorem File.certificate_single (ok : f.arithmeticOnly = true) (good : f.sameAt n) :
    f.certificate (.fix n) = true := by
  rw [arithmeticOnly,Bool.and_eq_true] at ok
  apply List.all_eq_true.mpr
  intro p _
  rw [coordinate,Coord.single_strict,Coord.compute]
  by_cases h : p.compute n < n
  · rw [decide_eq_true h]
    obtain ⟨v,hv⟩ := traceBack_single f.edit.steps n p
    obtain ⟨u,hu⟩ := traceBack_single f.spec.steps n p
    rw [hv,hu]
    obtain ⟨left,lv⟩ := traceBack_sound (Span.at_fix ⟨1,0,by decide⟩ n) ok.1 hv
    obtain ⟨right,rv⟩ := traceBack_sound (Span.at_fix ⟨1,0,by decide⟩ n) ok.2 hu
    exact Route.agree_single left right
      (fun c => (lv c).symm.trans ((good c _ h).trans (rv c)))
  · rw [decide_eq_false h]

end ECMA.Arrays.Sparse.RangeOps
