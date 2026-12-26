import RuntimeCertificate

/- The only public operation is fee. Its two operands come from different
   modules, each calling the same magnitude helper. The postcondition fixes
   the resulting BigInt, so the client need not inspect either operand. -/
namespace Example.Runtime
open Source Scalar Comparison

def request (x : Int) := Request.call (letters "fee") [.big x]

def procedure : ECMA.Proc := jsProgram[6]'(by decide)

theorem charge (x : Int) : ECMA.Returns jsProgram 6 7 [.big x] (.big 1) := by
  obtain ⟨_, _, sig, _, _, all⟩ :=
    runtime_results (i := 6) (j := 7) (by decide +kernel)
  cases sig.symm.trans signature3.1
  obtain ⟨result, valid, accepted, actual⟩ := all [.big x] (.big x .nil)
  cases valid with
  | big n _ =>
    have post := accepted.2
    simp only [List.cons_append, List.nil_append] at post
    rw [interpret7 x n] at post
    simp [src7, Term.execute, Outcome.observe, Except.map] at post
    exact post ▸ actual

theorem fee (x : Int) :
    ECMA.Exports jsProgram projectEntry (letters "fee") [.big x] (.ok (.big 1)) := by
  obtain ⟨vs, v, hvs, hv, applied, _⟩ := charge x
  cases hvs
  cases hv
  exact applied.exported (f := procedure) (by rfl') (by rfl')

theorem only_result (x : Int) (c : ECMA.Completion) :
    ECMA.Exports jsProgram projectEntry (letters "fee") [.big x] c ↔ c = .ok (.big 1) := by
  constructor
  · rintro ⟨_, seen, _, ran⟩
    obtain ⟨_, first, _, ok⟩ := fee x
    obtain rfl := Option.some.inj (seen.symm.trans first)
    exact ran.unique ok
  · rintro rfl; exact fee x

theorem cost : ECMA.cost jsProgram procedure = 47 := by decide +kernel

theorem interpreter (x : Int) :
    ECMA.invoke jsProgram 47 projectEntry (letters "fee") [.big x] =
      .done (.ok (.big 1)) := by
  have found : ECMA.findProc jsProgram projectEntry (letters "fee") = some procedure := by rfl'
  rw [← cost, runtime_interpreter found]
  obtain ⟨_, seen, _, ran⟩ := fee x
  exact ⟨_, seen, ran⟩

-- This is a bound on the number of ECMA.Step transitions. One fewer
-- transition already fails to finish for the concrete input -1n.
theorem tight :
    ECMA.invoke jsProgram 46 projectEntry (letters "fee") [.big (-1)] = .outOfFuel := by rfl'

theorem exact_budget (n : Nat) :
    (∀ x : Int, ECMA.invoke jsProgram n projectEntry (letters "fee") [.big x] =
      .done (.ok (.big 1))) ↔ 47 ≤ n := by
  have found : ECMA.findProc jsProgram projectEntry (letters "fee") = some procedure := by rfl'
  have small := tight
  have sufficient := interpreter
  simp only [ECMA.invoke, found] at small sufficient ⊢
  constructor
  · intro all
    apply Nat.le_of_not_lt
    intro insufficient
    have done := all (-1)
    have stable := ECMA.run_stable (n := n) (m := 46)
      (s := ECMA.start procedure [.big (-1)]) (p := jsProgram)
      (by rw [done]; exact nofun) (by omega)
    rw [small, done] at stable
    cases stable
  · intro enough x
    rw [ECMA.run_stable (by rw [sufficient x]; exact nofun) enough, sufficient]

theorem named : Named programVersion (.pair 6 7) (letters "fee") := by decide +kernel

theorem ready (x : Int) : (request x).Ready programVersion .big :=
  .call named signature3.1 (.big x .nil)

theorem query (x : Int) :
    ECMA.query jsProgram projectEntry (request x) = some (.big 1) :=
  ECMA.query_complete runtime_bound (vs := [.big x]) rfl (fee x)

theorem reply (x : Int) :
    ECMA.reply jsProgram projectEntry (ECMA.resultKind programVersion) (request x) =
      some (.big 1) := by
  have ok : Verified programVersion := ⟨source_typed, canonical⟩
  simp only [ECMA.reply, ECMA.resultKind_ready ok (ready x), query x,
    Option.bind_eq_bind, Option.bind_some]
  rfl

theorem visible_iff (q : Request) : ECMA.Visible jsProgram projectEntry q ↔
    Project.requestName q = letters "fee" := by
  let offered := jsProgram.filterMap fun f =>
    if f.file == projectEntry && f.exported then some f.name else none
  have parsed : offered = [letters "fee"] := by decide +kernel
  have lookup : ECMA.Visible jsProgram projectEntry q ↔ Project.requestName q ∈ offered := by
    simp [offered, List.mem_filterMap, ECMA.Visible, and_assoc, and_comm, and_left_comm]
  rw [lookup, parsed, List.mem_singleton]

theorem reject (q : Request) (privateName : Project.requestName q ≠ letters "fee")
    (next : Datum → Client) :
    ECMA.runPublic jsProgram projectEntry (ECMA.resultKind programVersion)
      (.ask q next) = none :=
  ECMA.hidden (fun seen => privateName ((visible_iff q).mp seen)) next

theorem reject_after_fee (x : Int) (q : Request) (privateName : Project.requestName q ≠ letters "fee")
    (next : Datum → Client) :
    ECMA.runPublic jsProgram projectEntry (ECMA.resultKind programVersion)
      (.ask (request x) fun _ => .ask q next) = none := by
  rw [ECMA.runPublic, reply]
  simp only [Option.bind_eq_bind, Option.bind_some, reject q privateName next, Option.bind_none]

-- Later calls can depend on the returned value.
def adaptive (x : Int) : Client :=
  .ask (request x) fun
    | .big y => .ask (request (x + y)) .done
    | other => .done other

theorem adaptive_calls (x : Int) :
    ECMA.runPublic jsProgram projectEntry (ECMA.resultKind programVersion) (adaptive x) =
      some ([(request x, .big 1), (request (x + 1), .big 1)], .big 1) := by
  simp only [adaptive, ECMA.runPublic, reply, Option.bind_eq_bind, Option.bind_some]

-- Add each actual reply and preserve the full order, including duplicates.
def accumulate : List Int → Int → Client
  | [], total => .done (.big total)
  | x :: xs, total => .ask (request x) fun
      | .big y => accumulate xs (total + y)
      | other => .done other

theorem accumulate_typed (xs : List Int) (total : Int) :
    Client.Typed programVersion .big (accumulate xs total) := by
  induction xs generalizing total with
  | nil => exact .done (.big total .nil)
  | cons x xs ih =>
    rw [accumulate]
    refine .ask (ready x) ?_
    intro y valid
    cases valid with
    | big n _ => exact ih (total + n)

theorem fees (xs : List Int) (total : Int) :
    ECMA.runPublic jsProgram projectEntry (ECMA.resultKind programVersion) (accumulate xs total) =
      some (xs.map (fun x => (request x, .big 1)), .big (total + xs.length)) := by
  induction xs generalizing total with
  | nil => simp only [accumulate, ECMA.runPublic, List.map_nil,
      List.length_nil, Int.natCast_zero, Int.add_zero]
  | cons x xs ih =>
    rw [accumulate, ECMA.runPublic, reply]
    simp only [Option.bind_eq_bind, Option.bind_some, ih, List.map_cons, List.length_cons,
      Int.natCast_succ, Int.add_assoc, Int.add_comm 1]

theorem events (xs : List Int) {step : Request × Datum}
    (member : step ∈ xs.map (fun x => (request x, .big 1))) :
    ECMA.Event jsProgram projectEntry step.1 step.2 :=
  ECMA.runPublic_event (fees xs 0) member

theorem project_fees (xs : List Int) (total : Int) :
    Project.runPublic projectModules projectEntry (accumulate xs total) =
      some (xs.map (fun x => (request x, .big 1)), .big (total + xs.length)) :=
  (runtime_matches.project_eq source_typed runtime_bound runtime_read
    project_emission project_checked (accumulate_typed xs total)).symm.trans (fees xs total)

end Example.Runtime
