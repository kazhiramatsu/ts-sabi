import RefinementCertificate

/- Use the same comparison as Advances.lean. Stop on the first response
   that reaches the target. Asking about the successor guarantees progress
   even when advance is permitted to return its argument unchanged. -/
namespace Example.Until
open Source Scalar Comparison

def request (current : Int) : Request :=
  .call (letters "advance") [.big (current + 1)]

def distance (target current : Int) := (target - current).toNat

def loop (target : Int) : Client.Iteration Int where
  active x := decide (x < target)
  body x := .ask (request x) .done
  next x response := match response with
    | .big y => y
    | _ => x
  finish := .big
  rank := distance target

def Within (start target : Int) (events : Client.History) (current : Int) :=
  start + (events.length : Int) ≤ current ∧
  current ≤ start + 3 * (events.length : Int) ∧ current ≤ max start (target + 2)

def Goal (start target : Int) : Client.Property := fun events result =>
  ∃ final : Int, result = .big final ∧ target ≤ final ∧ final ≤ max start (target + 2) ∧
    distance target start ≤ 3 * events.length ∧ events.length ≤ distance target start

theorem named : Named beforeFile (.pair 0 1) (letters "advance") := by decide +kernel

theorem progress {x y : Int} (ok : Request.Specifies beforeFile (request x) (.big y)) :
    x + 1 ≤ y ∧ y ≤ x + 3 := by
  have found := Request.resolved before_verified named
  simp only [request, Request.Specifies, found, Option.some.injEq,
    Coverage.Task.pair.injEq] at ok
  obtain ⟨_, _, ⟨rfl, rfl⟩, h⟩ := ok
  have accepted := (allows_iff (args := [.big (x + 1)]) (x := .big y)
    (Original.interpret1 (x + 1) y)).mp h
  simp [Original.src1] at accepted
  grind

theorem initial (start target : Int) : Within start target [] start := by
  simp [Within]
  omega

theorem rule (start target : Int) :
    (loop target).Rule beforeFile .big (Within start target) (distance target) := by
  refine ⟨fun _ x _ _ => .big x .nil, ?_⟩
  intro prior x inv live
  have ready : Request.Ready beforeFile (request x) .big :=
    .call named Original.signature0.1 (.big (x + 1) .nil)
  refine ⟨.big, .big, ready, ?_⟩
  intro response typed accepted
  cases typed with
  | big y _ =>
    obtain ⟨lo, hi⟩ := progress accepted
    refine ⟨.big y .nil, ?_⟩
    simp only [loop, Within, distance, decide_eq_true_eq, List.length_append,
      List.length_cons, List.length_nil] at live inv ⊢
    omega

-- Intermediate replies obey the same bounds, even after an upgrade.
theorem intermediate {start target x : Int} {events : Client.History} {n : Nat}
    (steps : (loop target).Steps afterFile start events n x) :
    Within start target events x ∧ events.length + distance target x ≤ distance target start := by
  have next := (rule start target).refine (b := afterFile) source_refines
    before_verified.2 after_verified.2
  have result := steps.bounds after_verified next (initial start target)
  exact ⟨result.1, result.2.2⟩

theorem original (start target : Int) :
    Client.Ensures beforeFile .big ((loop target).client start) (Goal start target) := by
  apply ((rule start target).ensures (initial start target)).weaken
  rintro vs _ ⟨_, y, _, inv, done, rfl, _, cost⟩
  refine ⟨y, rfl, ?_⟩
  simp only [loop, Within, distance, List.nil_append, decide_eq_false_iff_not] at inv done cost ⊢
  omega

theorem transferred (start target : Int) :
    Client.Ensures afterFile .big ((loop target).client start) (Goal start target) :=
  source_reuses_proofs (original start target)

theorem result (start target : Int) :
    ∃ vs y, Client.run afterFile ((loop target).client start) = some (vs, .big y) ∧
      target ≤ y ∧ y ≤ max start (target + 2) ∧ distance target start ≤ 3 * vs.length ∧
      vs.length ≤ distance target start := by
  obtain ⟨vs, _, ran, _, y, rfl, bounds⟩ := (transferred start target).sound after_verified
  exact ⟨vs, y, ran, bounds⟩

-- The stronger replacement contract fixes both the number of calls and
-- the answer. No inspection of the replacement implementation is needed.
theorem replacement : Named afterFile (.pair 3 4) (letters "advance") := by decide +kernel

theorem stride {x y : Int} (ok : Request.Specifies afterFile (request x) (.big y)) :
    y = x + 2 := by
  have found := Request.resolved after_verified replacement
  simp only [request, Request.Specifies, found, Option.some.injEq,
    Coverage.Task.pair.injEq] at ok
  obtain ⟨_, _, ⟨rfl, rfl⟩, h⟩ := ok
  have accepted := (allows_iff (args := [.big (x + 1)]) (x := .big y)
    (Replacement.interpret4 (x + 1) y)).mp h
  simp [Replacement.src4] at accepted
  grind

theorem tally {start target x : Int} {events : Client.History} {n : Nat}
    (steps : (loop target).Steps afterFile start events n x) :
    x = start + 2 * (events.length : Int) ∧ x ≤ max start (target + 1) := by
  induction steps with
  | nil => simp; omega
  | @more s _ _ _ _ _ live batch _ ih =>
    obtain ⟨_, _, _, rfl, ready, valid, spec, tail⟩ := batch
    obtain ⟨rfl, rfl⟩ := tail
    have known : Request.Ready afterFile (request s) .big :=
      .call replacement Replacement.signature2.1 (.big (s + 1) .nil)
    cases known.result_kind after_verified ready
    cases valid with
    | big y _ =>
      have eq := stride spec
      simp only [loop, decide_eq_true_eq, List.cons_append, List.nil_append,
        List.length_cons] at live ih ⊢
      omega

theorem exact_calls (start target : Int) :
    ∃ vs, Client.run afterFile ((loop target).client start) =
        some (vs, .big (start + 2 * (vs.length : Int))) ∧
      vs.length = (distance target start + 1) / 2 := by
  have next := (rule start target).refine (b := afterFile) source_refines
    before_verified.2 after_verified.2
  obtain ⟨vs, _, y, ran, _, steps, _, done, _⟩ :=
    next.total after_verified (initial start target)
  obtain ⟨value, limit⟩ := tally steps
  refine ⟨vs, ?_, ?_⟩
  · rw [← value]
    exact ran
  · simp only [loop, distance, decide_eq_false_iff_not] at done ⊢
    omega

end Example.Until
#print axioms Example.Until.intermediate
#print axioms Example.Until.original
#print axioms Example.Until.transferred
#print axioms Example.Until.result
#print axioms Example.Until.exact_calls
