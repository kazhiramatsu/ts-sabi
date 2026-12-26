import EmittedCertificate

/- Use the JavaScript certificate for unique.ts. An external client calls
   next until an observed reply reaches its target. The proof uses only
   next_ensures to determine the value of each reply. -/
namespace Example.Emitted
open Source Scalar Comparison

def query (x : Int) : Request := .call (letters "next") [.big x]

def distance (target current : Int) : Nat := (target - current).toNat

def loop (target : Int) : Client.Iteration Int where
  active x := decide (x < target)
  body x := .ask (query x) .done
  next x result := match result with
    | .big y => y
    | _ => x
  finish := .big
  rank := distance target

def history (start : Int) (count : Nat) : Client.History :=
  (List.range count).map fun (i : Nat) =>
    let x := start + (i : Int)
    (query x, .big (x + 1))

def Invariant (start target : Int) (events : Client.History) (x : Int) :=
  events = history start events.length ∧
    x = start + (events.length : Int) ∧ x ≤ max start target

theorem named : Named programVersion (.pair 0 1) (letters "next") := by decide +kernel

theorem reply {x y : Int} (accepted : Request.Specifies programVersion (query x) (.big y)) :
    y = x + 1 := by
  have verified : Verified programVersion := ⟨source_typed, canonical⟩
  have found := Request.resolved verified named
  simp only [query, Request.Specifies, found, Option.some.injEq,
    Coverage.Task.pair.injEq] at accepted
  obtain ⟨_, _, ⟨rfl, rfl⟩, h⟩ := accepted
  have ok := (allows_iff (args := [.big x]) (x := .big y) (interpret1 x y)).mp h
  simp [src1] at ok
  omega

theorem rule (start target : Int) :
    (loop target).Rule programVersion .big (Invariant start target) (distance target) := by
  refine ⟨fun _ x _ _ => .big x .nil, ?_⟩
  intro prior x inv live
  have ready : Request.Ready programVersion (query x) .big :=
    .call named signature0.1 (.big x .nil)
  refine ⟨.big, .big, ready, ?_⟩
  intro response typed accepted
  cases typed with
  | big y _ =>
    rw [reply accepted]
    obtain ⟨seen, count, bound⟩ := inv
    refine ⟨.big _ .nil, ?_⟩
    simp only [loop, Invariant, distance, decide_eq_true_eq, List.length_append,
      List.length_cons, List.length_nil] at live ⊢
    refine ⟨⟨?_, by omega, by omega⟩, by omega, by omega⟩
    simp only [history, List.range_succ, List.map_append, List.map_cons, List.map_nil]
    unfold history at seen
    rw [← seen, count]

theorem visible (start : Int) (n : Nat) : JavaScript.Public sourceText (history start n) := by
  have shown : JavaScript.exposed (JavaScript.expectedBindings sourceText) (query 0) :=
    by decide +kernel
  intro step mem
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
  exact shown

-- This also covers an empty trace when the initial value meets the goal.
theorem result (start target : Int) :
    JavaScript.runPublic programVersion emittedText ((loop target).client start) =
      some (history start (distance target start), .big (max start target)) := by
  have initial : Invariant start target [] start := by
    simp [Invariant, history]
    omega
  obtain ⟨vs, _, u, ran, _, _, last, stopped, _⟩ :=
    javascript_agrees.iteration source_typed (rule start target) initial
  simp only [List.nil_append, Invariant, loop, decide_eq_false_iff_not] at last stopped
  obtain ⟨seen, count, bound⟩ := last
  have final : u = max start target := by omega
  have size : vs.length = distance target start := by unfold distance; omega
  rw [size] at seen
  rw [javascript_agrees.run_eq, seen, final] at ran
  exact javascript_public.mpr ⟨ran, visible _ _⟩

end Example.Emitted
