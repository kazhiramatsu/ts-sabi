import UniqueCertificate

/- This example consumes the standalone --require-unique certificate for
   proofs/unique.ts. The first function is next, with contract at index 1.
   Neither result assumes a bound on the input or number of calls. -/
namespace Example
open Source Scalar

def nextCall : Stage := ⟨0, 1, [], []⟩
def increments (n : Nat) := (List.replicate n [nextCall]).flatten

theorem iterations (n : Nat) : Pipeline sourceText declarations .big (increments n) .big := by
  have one : Pipeline sourceText declarations .big [nextCall] .big :=
    .step (left := []) (right := []) (next := .big) (by decide +kernel)
      signature0.1 .nil .nil (.done _)
  exact one.repeated n

def intermediate (n : Nat) (x : Int) : List Datum :=
  (List.range n).map fun k : Nat => .big (x + k + 1)

theorem intermediate_succ (n : Nat) (x : Int) :
    intermediate (n + 1) x = .big (x + 1) :: intermediate n (x + 1) := by
  simp only [intermediate, List.range_succ_eq_map, List.map_cons, List.map_map,
    Int.ofNat_zero, Int.add_zero, List.cons.injEq, true_and]
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply]
  congr 1
  omega

theorem next_collect (n : Nat) (x : Int) :
    Pipeline.collect sourceText declarations (increments n) (.big x) =
      some (intermediate n x, .big (x + n)) := by
  induction n generalizing x with
  | zero => simp [increments, Pipeline.collect, intermediate]
  | succ n ih =>
    have call : invoke sourceText declarations nextCall.body (nextCall.arguments (.big x)) =
        some (.ok (.big (x + 1))) := by
      rw [show nextCall.arguments (.big x) = [.big x] from rfl,
          show nextCall.body = 0 from rfl, interpret0]
      rfl
    rw [show increments (n + 1) = nextCall :: increments n by
          simp [increments, List.replicate_succ], Pipeline.collect, call]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [ih, intermediate_succ, show x + 1 + (n : Int) = x + ((n + 1 : Nat) : Int) by omega]
    rfl

theorem next_spec (n : Nat) (x : Int) (y : Datum) :
    Pipeline.Post sourceText declarations (increments n) (.big x) y ↔
      y = .big (x + n) := by
  rw [source_post_iff (iterations n) (.big x .nil), Pipeline.run_iff_collect, next_collect]
  simp [eq_comm]

theorem next_trace (n : Nat) (x : Int) (vs : List Datum) (y : Datum) :
    Pipeline.Trace sourceText declarations (increments n) (.big x) vs y ↔
      vs = intermediate n x ∧ y = .big (x + n) := by
  obtain ⟨ws, z, _, _, _, collected, unique⟩ := source_trace (iterations n) (.big x .nil)
  rw [next_collect, Option.some.injEq, Prod.mk.injEq] at collected
  rw [unique, ← collected.1, ← collected.2]
  simp only [eq_comm]

end Example
#print axioms Example.next_trace
#print axioms Example.next_spec
