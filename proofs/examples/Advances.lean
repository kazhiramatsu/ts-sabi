import RefinementCertificate

/- The client only assumes the old contract: one call raises the value
   by at most two, and never lowers it. Reuse the proof for a replacement
   with a new helper, even though each response differs from the old one. -/
namespace Example
open Source Scalar Comparison

def advance (x : Int) : Request := .call (letters "advance") [.big x]

def repeatCalls : Nat → Int → Client
  | 0, x => .done (.big x)
  | n + 1, x => .ask (advance x) fun
    | .big y => repeatCalls n y
    | _ => .done (.big 0)

def Bound (n : Nat) (x : Int) : Client.Property := fun events result =>
  events.length = n ∧ ∃ y, result = .big y ∧ x ≤ y ∧ y ≤ x + 2 * (n : Int)

theorem named : Named beforeFile (.pair 0 1) (letters "advance") := by decide +kernel

theorem step {x y : Int} (ok : Request.Specifies beforeFile (advance x) (.big y)) :
    x ≤ y ∧ y ≤ x + 2 := by
  have found := Request.resolved before_verified named
  simp only [advance, Request.Specifies, found, Option.some.injEq,
    Coverage.Task.pair.injEq] at ok
  obtain ⟨_, _, ⟨rfl, rfl⟩, h⟩ := ok
  have accepted := (allows_iff (args := [.big x]) (x := .big y) (Original.interpret1 x y)).mp h
  simp [Original.src1] at accepted
  grind

theorem original (n : Nat) (x : Int) :
    Client.Ensures beforeFile .big (repeatCalls n x) (Bound n x) := by
  induction n generalizing x with
  | zero => exact ⟨.big x .nil, rfl, x, rfl, by omega, by omega⟩
  | succ n ih =>
    have ready : Request.Ready beforeFile (advance x) .big :=
      .call named Original.signature0.1 (.big x .nil)
    refine ⟨_, ready, ?_⟩
    intro y typed spec
    cases typed with
    | big a _ =>
      have limits := step spec
      apply (ih a).weaken
      rintro vs _ ⟨len, z, rfl, lo, hi⟩
      exact ⟨by simp [len], z, rfl, by omega, by omega⟩

theorem transferred (n : Nat) (x : Int) :
    Client.Ensures afterFile .big (repeatCalls n x) (Bound n x) :=
  source_reuses_proofs (original n x)

theorem result (n : Nat) (x : Int) :
    ∃ events y, Client.run afterFile (repeatCalls n x) = some (events, .big y) ∧
      events.length = n ∧ x ≤ y ∧ y ≤ x + 2 * (n : Int) := by
  obtain ⟨vs, _, ran, _, size, z, rfl, bounds⟩ := (transferred n x).sound after_verified
  exact ⟨vs, z, ran, size, bounds⟩

end Example
#print axioms Example.original
#print axioms Example.transferred
#print axioms Example.result
