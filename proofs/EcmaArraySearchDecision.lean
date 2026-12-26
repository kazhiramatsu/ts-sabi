import EcmaArrayPredicateBudget

namespace ECMA.Arrays.Search

/- An empty input determines the query's miss value. If the two miss
   values agree, every remaining failure has a singleton witness with
   its capture and item drawn from the same sign region as the failure. -/
open Methods Threshold

def Query.rules (q : Query) (name : Option Ident) := guards (closure name q.item) q.test

def File.rules (f : File) : Option (List Rule) := do
  return (← f.body.rules f.capture) ++ (← f.spec.rules f.postCapture)

def File.supported (f : File) := f.body.miss != f.spec.miss || f.rules.isSome

def File.estimate (f : File) :=
  if f.body.miss = f.spec.miss then (f.rules.map volume).getD 0 else 0

def File.disagrees (f : File) (point : Int × Int) :=
  f.test point.1 point.2 != f.expected point.1 point.2

def File.findExact (f : File) : Option (List Int × Int) :=
  if f.body.miss = f.spec.miss then do
    let rules ← f.rules
    let (c,x) ← (sample rules).eraseDups.find? f.disagrees
    return ([x],c)
  else some ([],0)

def File.decideAll (f : File) := f.supported && f.findExact.isNone

variable {f : File} {c x d y : Int} {rules : List Rule} {xs : List Int}

theorem Query.matches_iff (q : Query) (name : Option Ident) (ok : q.rules name = some rules)
    (same : Equivalent rules c x d y) :
    q.matches (close name c) x = q.matches (close name d) y := by
  have agree := guards_correct (closure_correct name q.item c x) (closure_correct name q.item d y)
    q.test ok same
  rw [Query.matches,Query.matches,Query.apply,Query.apply,agree]

theorem File.preserves (ok : f.rules = some rules) (same : Equivalent rules c x d y) :
    f.test c x = f.test d y ∧ f.expected c x = f.expected d y := by
  obtain ⟨left,hl,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨right,hr,both⟩ := Option.bind_eq_some_iff.mp rest
  cases both
  exact ⟨f.body.matches_iff _ hl same.append.1,f.spec.matches_iff _ hr same.append.2⟩

theorem File.complete (ok : f.supported = true) (found : f.findExact = none) :
    f.body.miss = f.spec.miss ∧ ∀ c x, f.test c x = f.expected c x := by
  rw [findExact] at found
  split at found
  next eq =>
    simp only [supported,eq,bne_self_eq_false,Bool.false_or] at ok
    obtain ⟨rules,hr⟩ := Option.isSome_iff_exists.mp ok
    simp only [hr,bind,Option.bind] at found
    cases answer : (sample rules).eraseDups.find? f.disagrees with
    | some pair =>
      obtain ⟨d,y⟩ := pair
      rw [answer] at found
      contradiction
    | none =>
      refine ⟨eq,fun c x => ?_⟩
      obtain ⟨⟨d,y⟩,hit,same⟩ := sample_complete rules c x
      have test := List.find?_eq_none.mp answer _ (List.mem_eraseDups.mpr hit)
      obtain ⟨l,r⟩ := File.preserves hr same
      rw [l,r]
      exact Decidable.byContradiction fun neq => test (bne_iff_ne.mpr neq)
  contradiction

theorem File.failed (found : f.findExact = some (xs,c)) :
    xs.length ≤ 1 ∧ f.judge xs c = false ∧ (xs = [] ∨ f.body.miss = f.spec.miss) := by
  rw [findExact] at found
  split at found
  next eq =>
    obtain ⟨rs,_,result⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨⟨d,y⟩,hit,ret⟩ := Option.bind_eq_some_iff.mp result
    have diff := List.find?_some hit
    have mismatch : f.test d y ≠ f.expected d y := bne_iff_ne.mp diff
    cases ret
    refine ⟨Nat.le_refl _,?_,Or.inr eq⟩
    rw [Bool.eq_false_iff,ne_eq,answer_iff]
    change ¬ (([y].any (f.test c) != f.body.miss) = ([y].any (f.expected c) != f.spec.miss))
    simp [eq,mismatch]
  next diff =>
    cases found
    refine ⟨Nat.zero_le _,?_,Or.inl rfl⟩
    rw [Bool.eq_false_iff,ne_eq,answer_iff]
    simp [Query.answer,diff]

end ECMA.Arrays.Search
