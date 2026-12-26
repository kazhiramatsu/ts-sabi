import WeakCertificate

/- The nonnegative contract in ambiguous.ts permits infinitely many
   results. Two calls and addition of one still give a positive integer.
   Only the interpretation of the postcondition is needed below. -/
namespace Example
open Source Scalar Comparison

def query (x : Int) : Request := .call (letters "nonnegative") [.big x]

theorem named : Named programVersion (.pair 0 1) (letters "nonnegative") := by decide +kernel

theorem ready (x : Int) : Request.Ready programVersion (query x) .big :=
  .call named signature0.1 (.big x .nil)

theorem allowed (x y : Int) :
    Request.Specifies programVersion (query x) (.big y) ↔ 0 ≤ y := by
  have found := Request.resolved (a := programVersion) ⟨source_typed, canonical⟩ named
  have post := allows_iff (args := [.big x]) (x := .big y) (interpret1 x y)
  simp only [query, Request.Specifies, found, Option.some.injEq, Coverage.Task.pair.injEq]
  change (∃ i j, (0 = i ∧ 1 = j) ∧ Allows sourceText declarations j [.big x] (.big y)) ↔ _
  have check : Allows sourceText declarations 1 [.big x] (.big y) ↔ 0 ≤ y := by
    rw [post]
    simp [src1]
    exact decide_eq_true_iff
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, h⟩
    exact check.mp h
  · exact fun h => ⟨0, 1, ⟨rfl, rfl⟩, check.mpr h⟩

def combine (x y : Int) : Client :=
  .ask (query x) fun
    | .big a => .ask (query y) fun
      | .big b => .done (.big (a + b + 1))
      | _ => .done (.big 0)
    | _ => .done (.big 0)

def Positive : Client.Property := fun _ result => ∃ n, result = .big n ∧ 0 < n

theorem combine_positive (x y : Int) :
    Client.Ensures programVersion .big (combine x y) Positive := by
  refine ⟨_, ready x, ?_⟩
  intro first typed spec
  cases typed with
  | big a _ =>
    have ha := (allowed x a).mp spec
    refine ⟨_, ready y, ?_⟩
    intro second valid claim
    cases valid with
    | big b _ =>
      have hb := (allowed y b).mp claim
      exact ⟨.big _ .nil, _, rfl, by omega⟩

theorem positive (x y : Int) :
    ∃ events n, Client.run programVersion (combine x y) = some (events, .big n) ∧ 0 < n := by
  obtain ⟨vs, _, ran, _, n, rfl, pos⟩ := source_property (combine_positive x y)
  exact ⟨vs, n, ran, pos⟩

-- We cannot conclude that the output must be one, even at x = y = 0.
-- This is a limitation of the specification, not a failed implementation.
theorem not_fixed :
    ¬ Client.Ensures programVersion .big (combine 0 0) (fun _ z => z = .big 1) := by
  intro proof
  have possible : Client.Trace programVersion (combine 0 0)
      [(query 0, .big 1), (query 0, .big 0)] (.big 2) :=
    ⟨_, _, _, rfl, ready 0, .big _ .nil, (allowed _ _).mpr (by decide),
      _, _, _, rfl, ready 0, .big _ .nil, (allowed _ _).mpr (by decide), rfl, rfl⟩
  have verified : Verified programVersion := ⟨source_typed, canonical⟩
  have impossible := (proof.all_traces verified possible).2
  cases impossible

end Example
#print axioms Example.positive
#print axioms Example.not_fixed
