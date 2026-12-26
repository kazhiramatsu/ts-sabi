import EcmaRecursiveClient

namespace ECMA.Recursion.Tests
open Primitive Source Source.Scalar Source.Comparison

private def sum : Proc := ⟨[], [], true, [115], [[110]],
  .cond (.bin .le (.var [110]) (.lit (.big 0))) (.lit (.big 0))
    (.bin .add (.var [110]) (.call [115] [.bin .sub (.var [110]) (.lit (.big 1))]))⟩

private def helper : Proc := ⟨[], [], false, [104], [[110]], .var [110]⟩
private def p : Program := [sum, helper]
private def request (x : Int) : Request := .call [115] [.big x]
private def kinds (_ : Request) : Option Kind := some .big
private def adaptive := Client.ask (request 2) fun answer =>
  match answer with
  | .big n => .ask (request n) .done
  | _ => .ask (.call [104] []) .done
private def log : Client.History := [(request 2, .big 3), (request 3, .big 6)]

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

example : ECMA.read (letters "
  export function s(n){ if(n<=0n) return 0n; return n+s(n-1n); }
  function h(n){ return n; }") = some p := by rfl'
example : ¬Bounded p := by decide +kernel

private theorem enough : runPublic p [] kinds 68 adaptive = some (log, .big 6) := by rfl'
private theorem short : runPublic p [] kinds 67 adaptive = none := by rfl'
example : reply p [] kinds 48 (request 2) = some (.big 3) := by rfl'

-- The first call returns 3. The next argument is 3, so the second call
-- returns 6. A per-call budget of 68 suffices for the complete client.
example (fuel : Nat) :
    runPublic p [] kinds fuel adaptive = if 68 ≤ fuel then some (log, .big 6) else none := by
  split
  · exact runPublic_stable enough (by assumption)
  · cases hit : runPublic p [] kinds fuel adaptive with
    | none => rfl
    | some pair =>
      obtain ⟨events, y⟩ := pair
      have wrong := runPublic_stable hit (later := 67) (by omega)
      rw [short] at wrong
      contradiction

example (step : Request × Datum) (mem : step ∈ log) :
    Event p [] step.1 step.2 := runPublic_event enough mem

example (fuel : Nat) :
    runPublic p [] kinds fuel (.ask (request 2) (fun z => .ask (.call [104] [z]) .done)) =
      none := by
  rw [runPublic]
  cases hit : reply p [] kinds fuel (request 2) with
  | none => rfl
  | some z =>
    have refused : ¬ Visible p [] (.call [104] [z]) := by
      simp [Visible, p, sum, helper, Project.requestName]
    simp only [Option.bind_eq_bind, Option.bind_some, hidden refused, Option.bind_none]

example {σ : Type} (host : Purity.Host σ) (state : σ) (fuel : Nat) (h : 68 ≤ fuel) :
    Purity.execute p host fuel (start sum [.big 3]) state =
      (.done (.ok (.big 6)), state, []) := by
  have entry : (request 3, Datum.big 6) ∈ log := by simp [log]
  obtain ⟨f, vs, v, found, _, args, ret, always⟩ :=
    runPublic_pure (by decide +kernel) (by decide +kernel) (by decide +kernel) enough entry
  have eqf : f = sum := Option.some.inj (found.symm.trans (by rfl))
  have eqa : vs = [.big 3] := Option.some.inj (args.symm.trans (by rfl))
  have eqr : v = .big 6 := Option.some.inj (ret.symm.trans (by rfl))
  subst f vs v
  exact always fuel h host state

end ECMA.Recursion.Tests
