import EcmaArrayRangeChain
import EcmaArraySpliceDense
import EcmaArrayStackFile

/- Dense bigint specialization for source programs. A missing slot
   cannot occur, so a symbolic choice needs only an original index or
   a constant. Each signed uint32-magnitude literal has exact binary64
   conversion. Both +0 and -0 normalize to the beginning of a range. -/
namespace ECMA.Arrays.Sparse.RangeOps
open Primitive Splice

structure Index where
  offset : Int
  small : offset.natAbs ≤ maxLength
  deriving DecidableEq

def Index.number (x : Index) : JSNumber := .fromBig x.offset

def Index.position (x : Index) (n : Nat) :=
  if x.offset < 0 then n - x.offset.natAbs else min x.offset.toNat n

def stopAt (n : Nat) : Option Index → Nat
  | none => n
  | some x => x.position n

inductive Step where
  | reverse
  | toReversed
  | copyWithin (target start : Index) (stop : Option Index)
  | fill (value : Indexed.Formula) (start : Index) (stop : Option Index)
  deriving DecidableEq

def Step.method (c : Int) : Step → Method
  | .reverse => .reverse
  | .toReversed => .toReversed
  | .copyWithin target start stop => .copyWithin target.number start.number (stop.map Index.number)
  | .fill e start stop => .fill (.big (e.value c 0 0)) start.number (stop.map Index.number)

def Step.runtime (c : Int) : Step → Option Method
  | .fill e start stop => do
    let v ← Stack.computed e c 0
    return .fill (.big v) start.number (stop.map Index.number)
  | step => some (step.method c)

inductive Pick where
  | source (index : Nat)
  | constant (value : Int)
  deriving DecidableEq

def Pick.lookup (xs : List Int) : Pick → Int
  | .source i => xs[i]?.getD 0
  | .constant x => x

def Pick.inside (n : Nat) : Pick → Prop
  | .source i => i < n
  | .constant _ => True

def Pick.compose (f : Nat → Pick) : Pick → Pick
  | .source i => f i
  | .constant x => .constant x

def range (n : Nat) (target start : Index) (stop : Option Index) : Interval :=
  let src := start.position n
  let dst := target.position n
  ⟨src,dst,min (stopAt n stop - src) (n - dst)⟩

def Step.pick (c : Int) (n i : Nat) : Step → Pick
  | .reverse | .toReversed => .source (n-1-i)
  | .copyWithin target start stop => .source (origin (range n target start stop) i)
  | .fill e start stop =>
    if start.position n ≤ i ∧ i < stopAt n stop then .constant (e.value c 0 0) else .source i

def pickAt (c : Int) (n : Nat) : List Step → Nat → Pick
  | [], i => .source i
  | m :: rest, i => (pickAt c n rest i).compose (fun j => m.pick c n j)

inductive Matches : Choice → Pick → Prop
  | source (i : Nat) (dense : Bool) : Matches (.source i dense) (.source i)
  | constant (x : Int) : Matches (.constant (.big x)) (.constant x)

theorem Index.exact (x : Index) : x.number.offset = .integer x.offset := by
  have bound := x.small
  exact JSNumber.offset_integer _ (JSNumber.fromBig_exact _ (by unfold maxLength at bound; omega))

theorem Index.clipped (x : Index) (n : Nat) : startIndex n x.number = x.position n := by
  simp only [startIndex, x.exact, position]
  split <;> first | rfl | omega

theorem stop_clipped (n : Nat) (stop : Option Index) :
    endIndex n (stop.map Index.number) = stopAt n stop := by
  cases stop
  · rfl
  · exact Index.clipped ..

theorem Step.runs (m : Step) (c : Int) : m.runtime c = some (m.method c) := by
  cases m <;> first | rfl | rw [runtime, Stack.computes]; rfl

theorem runtime_methods (steps : List Step) (c : Int) :
    steps.mapM (Step.runtime c) = some (steps.map (Step.method c)) := by
  induction steps with
  | nil => rfl
  | cons m rest ih =>
    rw [List.mapM_cons, Step.runs, ih]
    rfl

theorem Step.selected (m : Step) (c : Int) (n i : Nat) :
    Matches ((m.method c).pick n i) (m.pick c n i) := by
  cases m with
  | reverse | toReversed => exact .source ..
  | copyWithin target start stop =>
    simp only [method, Method.pick, interval, Index.clipped, stop_clipped, Step.pick, range]
    exact .source ..
  | fill e start stop =>
    simp only [method, Method.pick, covered, Index.clipped, stop_clipped, Step.pick, decide_eq_true_eq]
    split <;> constructor

theorem Matches.compose {q : Choice} {v : Pick} {f : Nat → Choice} {g : Nat → Pick}
    (endAt : Matches q v) (prior : ∀ j, Matches (f j) (g j)) :
    Matches (q.compose f) (v.compose g) := by
  cases endAt with
  | constant => exact .constant _
  | source i materialize =>
    rw [Choice.compose, Pick.compose]
    have ok := prior i
    generalize f i = q at ok ⊢
    generalize g i = p at ok ⊢
    cases ok <;> constructor

theorem selected (steps : List Step) (c : Int) (n i : Nat) :
    Matches (select n (steps.map (Step.method c)) i) (pickAt c n steps i) := by
  induction steps with
  | nil => exact .source ..
  | cons m rest ih => exact ih.compose (fun j => m.selected c n j)

theorem pick_inside (steps : List Step) (c : Int) {n i : Nat} (inside : i < n) :
    (pickAt c n steps i).inside n := by
  have h := select_inside (steps.map (Step.method c)) inside
  have linked := selected steps c n i
  generalize select n (steps.map (Step.method c)) i = q at *
  generalize pickAt c n steps i = v at *
  cases linked <;> exact h

theorem Matches.read {xs : List Int} {q : Choice} {v : Pick}
    (matchUp : Matches q v) (bound : v.inside xs.length) :
    q.read (copy xs) = some (.big (v.lookup xs)) := by
  cases matchUp with
  | constant => rfl
  | source i dense =>
    have h : i < xs.length := bound
    rw [Choice.read, present_copy, List.getElem?_eq_getElem h, Pick.lookup,
      List.getElem?_eq_getElem h]
    cases dense <;> rfl

end ECMA.Arrays.Sparse.RangeOps
