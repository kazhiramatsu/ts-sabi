import GenericPairRead

/- The object bound in this model admits object and callable identities.
   A TypeScript client can also supply a primitive through Number, Boolean
   or String. The client typing is an external observation. The theorems
   below concern the two readers, the actual arguments and the returned
   value. No structural typing rules for the client are assumed. -/
namespace ECMA.GenericPairs.Boundary
open Source (letters)
open ECMA.Assertions (Input Domain)
open ECMA.GenericFunctions (Refinement Within)

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

def ts := letters r#"export function both<T extends object, U extends object>(x: T, y: U): U {
    return x && y;
}
"#

def js := letters r#"export function both(x, y) {
    return x && y;
}
"#

def both : Function :=
  ⟨⟨letters "both", letters "x", letters "y",
    .branch (.input .left) (.output .right) (.output .left)⟩,
    ⟨letters "T", .object, .param⟩, ⟨letters "U", .object, .param⟩, .parameter .right⟩

def program : File := ⟨[both]⟩

theorem read : readPair ts js = some program := by rfl'

theorem paired : Corresponds ts js program := readPair_iff.mp read

theorem certified : ProgramCorrect ts js := paired.allProved (by rfl')

-- Exact domain, quantifying over all legal choices of T and U.
theorem arguments (x y : Input) :
    (∃ t u, both.first.Accepts t x ∧ both.second.Accepts u y) ↔
      Domain.object.Accepts x ∧ Domain.object.Accepts y := by
  constructor
  · rintro ⟨t, u, left, right⟩
    exact ⟨left.1 x left.2, right.1 y right.2⟩
  · rintro ⟨a,b⟩
    let refs : Refinement := fun v => Domain.object.Accepts v
    exact ⟨refs, refs, ⟨fun _ h => h, a⟩, ⟨fun _ h => h, b⟩⟩

def Runs (x y result : Input) : Prop :=
  (readTS ts).bind (fun f => invoke f.scripts (letters "both") x y) = some result ∧
  (readJS js).bind (fun code => invoke code (letters "both") x y) = some result

-- The value semantics accepts raw calls even outside the typed domain.
theorem executes (x y : Input) : Runs x y (if x.truth then y else x) := by
  have ran := paired.parsed.invoked (fn := both) (by simp [program]) x y
  have selected : both.body.execute x y = (if x.truth then y else x) := by
    change Side.pick x y (if x.truth then Side.right else Side.left) = _
    cases x.truth <;> rfl
  rw [selected] at ran
  exact ⟨ran, (paired.agrees _ x y).symm.trans ran⟩

theorem object_truth {x : Input} (ok : Domain.object.Accepts x) : x.truth = true := by
  cases x with
  | prim v =>
    change some v.tag = none at ok
    contradiction
  | obj | fn => rfl

theorem admitted {x y : Input} {t u : Refinement}
    (a : both.first.Accepts t x) (b : both.second.Accepts u y) :
    Runs x y y ∧ both.result.Accepts t u y := by
  have truth := object_truth ((arguments x y).mp ⟨t,u,a,b⟩).1
  exact ⟨by simpa only [truth, ite_true] using executes x y, b.2⟩

-- Exclusion holds for every T. The second argument is admissible, yet
-- the result fails every lawful U, including the entire object domain.
structure Outside (x y : Input) : Prop where
  excluded : ∀ t, ¬ both.first.Accepts t x
  allowed : ∃ u, both.second.Accepts u y
  actual : Runs x y x
  different : x ≠ y
  wrong : ∀ t u : Refinement, Within both.second.upper u → ¬ both.result.Accepts t u x

theorem outside {x y : Input} (falsy : x.truth = false) (ref : Domain.object.Accepts y) :
    Outside x y := by
  have no : ¬ Domain.object.Accepts x := by
    intro ok
    have := object_truth ok
    rw [falsy] at this
    contradiction
  refine ⟨fun _ h => no (h.1 x h.2), ?_, ?_, fun h => no (h.symm ▸ ref), ?_⟩
  · exact ⟨fun z => Domain.object.Accepts z, fun _ h => h, ref⟩
  · simpa only [falsy, Bool.false_eq_true, ite_false] using executes x y
  · exact fun _ _ restricted member => no (restricted x member)

-- A truthy primitive is excluded too, but this particular program
-- returns the second argument for it. Falsiness is the exact boundary.
theorem outside_iff {x y : Input} (ref : Domain.object.Accepts y) :
    Outside x y ↔ x.truth = false := by
  refine ⟨fun bad => ?_, fun h => outside h ref⟩
  cases h : x.truth with
  | false => rfl
  | true =>
    have ran := (executes x y).2
    simp only [h, ite_true] at ran
    exact False.elim (bad.different (Option.some.inj (bad.actual.2.symm.trans ran)))

theorem negativeZero (other : Nat) : Outside (.prim (.num .negZero)) (.obj other) :=
  outside rfl rfl

theorem booleanFalse (other : Nat) : Outside (.prim (.bool false)) (.obj other) :=
  outside rfl rfl

theorem emptyString (other : Nat) : Outside (.prim (.str [])) (.obj other) :=
  outside rfl rfl

end ECMA.GenericPairs.Boundary
