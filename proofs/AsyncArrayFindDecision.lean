import AsyncArrayFindLaw
import EcmaArrayMethodsExact

/- After reducing arbitrary input histories to [], [x], and [d,x],
   compile each observation to a formula in the capture c and element
   x. Use the certified piecewise-polynomial decision for each formula.
   Unsupported sign regions remain unsupported, never counterexamples. -/
namespace ECMA.AsyncArrayFind
open Arrays.Indexed (Formula)
open Arrays.Indexed.Pieces (rules failure failure_none failure_some width)
open Arrays.Threshold (Rule gridEstimate)
open Arrays.Methods (captured bindValue code choose store_bound store_captured
  code_correct choose_correct)

def Query.compile (q : Query) (name : Option Ident) : List Formula → Formula
  | [] => code (captured name) q.fallback
  | x :: tail => choose (bindValue (captured name) q.item x) q.condition x (q.compile name tail)

def values (items : List Formula) (c x : Int) := items.map (fun item => item.value c 0 x)

theorem Query.compile_value (q : Query) (name : Option Ident) (items : List Formula) (c x : Int) :
    (q.compile name items).value c 0 x = q.select name (values items c x) c := by
  induction items with
  | nil =>
    rw [compile,code_correct,store_captured]
    rfl
  | cons item rest ih =>
    rw [compile,choose_correct,store_bound,store_captured,ih]
    unfold select values
    rw [List.map_cons,output_cons]
    rfl

def File.probePair (f : File) : List Formula :=
  [code (captured f.capture) f.body.fallback,.input]

def File.difference (f : File) (items : List Formula) :=
  let lhs := f.body.compile f.capture items
  let rhs := f.spec.compile f.postCapture items
  if lhs = rhs then Formula.literal 0 else Formula.sub lhs rhs

theorem File.difference_value (f : File) (items : List Formula) (c x : Int) :
    (f.difference items).value c 0 x =
      f.returned (values items c x) c - f.wanted (values items c x) c := by
  unfold difference
  dsimp only
  rw [returned,wanted,← Query.compile_value,← Query.compile_value]
  split
  · next eq => rw [eq,Int.sub_self]; rfl
  · rfl

theorem File.pair_value (f : File) (c x : Int) :
    values f.probePair c x = [f.initial c,x] := by
  simp only [probePair,values,List.map_cons,List.map_nil,code_correct,store_captured]
  rfl

structure Plan where
  empty : List Rule
  single : List Rule
  pair : List Rule

def File.plan (f : File) : Option Plan := do
  return ⟨← rules (f.difference []),← rules (f.difference [.input]),
    ← rules (f.difference f.probePair)⟩

def File.supported (f : File) := f.plan.isSome

def budget (expr : Formula) (guards : List Rule) :=
  gridEstimate (width 2 1 expr) (width 3 2 expr) guards

def File.estimate (f : File) :=
  match f.plan with
  | none => 0
  | some p =>
    budget (f.difference []) p.empty + budget (f.difference [.input]) p.single +
    budget (f.difference f.probePair) p.pair

def File.findExact (f : File) : Option (List Int × Int) := do
  let p ← f.plan
  match failure (f.difference []) p.empty with
  | some (c,_) => return ([],c)
  | none =>
    match failure (f.difference [.input]) p.single with
    | some (c,x) => return ([x],c)
    | none =>
      let (c,x) ← failure (f.difference f.probePair) p.pair
      return ([f.initial c,x],c)

def File.decideAll (f : File) := f.supported && f.findExact.isNone

def File.inspection (f : File) : Option (List Int × Int) → Prop
  | none => ∀ xs c, f.judge xs c = true
  | some (xs,c) => xs.length ≤ 2 ∧ f.judge xs c = false ∧
    ∀ ys : List Int, ys.length < xs.length → ∀ d, f.judge ys d = true

section
variable {f : File} {plan : Plan} {guards : List Rule} {items : List Formula} {c x : Int}

theorem File.plan_ok (compiled : f.plan = some plan) :
    rules (f.difference []) = some plan.empty ∧
    rules (f.difference [.input]) = some plan.single ∧
    rules (f.difference f.probePair) = some plan.pair := by
  obtain ⟨_,h₀,rest⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨_,h₁,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,h₂,ret⟩ := Option.bind_eq_some_iff.mp rest
  cases ret
  exact ⟨h₀,h₁,h₂⟩

theorem File.agree (supported : rules (f.difference items) = some guards)
    (ok : failure (f.difference items) guards = none) (c x : Int) :
    f.returned (values items c x) c = f.wanted (values items c x) c := by
  have same := failure_none supported ok c x
  rw [f.difference_value] at same
  omega

theorem File.disagree (bad : failure (f.difference items) guards = some (c,x)) :
    f.judge (values items c x) c = false := by
  have diff := failure_some bad
  rw [f.difference_value] at diff
  exact beq_eq_false_iff_ne.mpr (by omega)

theorem File.inspect_exact (ok : f.supported = true) : f.inspection f.findExact := by
  obtain ⟨p,compiled⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨h₀,h₁,h₂⟩ := plan_ok compiled
  simp only [findExact,compiled,bind,Option.bind]
  cases empty : failure (f.difference []) p.empty with
  | some point =>
    obtain ⟨c,x⟩ := point
    exact ⟨Nat.zero_le _,disagree empty,fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩
  | none =>
    have start (c : Int) : f.returned [] c = f.wanted [] c := agree h₀ empty c 0
    cases single : failure (f.difference [.input]) p.single with
    | some point =>
      obtain ⟨c,x⟩ := point
      refine ⟨show 1 ≤ 2 by decide,disagree single,?_⟩
      intro ys lt d
      change ys.length < 1 at lt
      rw [List.eq_nil_of_length_eq_zero (by omega : ys.length = 0)]
      exact beq_iff_eq.mpr (start d)
    | none =>
      have one (c x : Int) : f.returned [x] c = f.wanted [x] c := agree h₁ single c x
      cases pair : failure (f.difference f.probePair) p.pair with
      | some point =>
        obtain ⟨c,x⟩ := point
        have bad := disagree pair
        rw [pair_value] at bad
        refine ⟨Nat.le_refl _,bad,?_⟩
        intro ys lt d
        change ys.length < 2 at lt
        cases ys with
        | nil => exact beq_iff_eq.mpr (start d)
        | cons y tail =>
          rw [List.length_cons] at lt
          rw [List.eq_nil_of_length_eq_zero (by omega : tail.length = 0)]
          exact beq_iff_eq.mpr (one d y)
      | none =>
        intro xs c
        apply f.complete c (start c) (one c) _ xs
        intro x
        have same := agree h₂ pair c x
        rwa [pair_value] at same

end
end ECMA.AsyncArrayFind
