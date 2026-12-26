import ProjectCertificate

/- Both price computations call the same dependency. The external client
   uses only the contract of fee and the exports of the entry module. -/
namespace Example.Fee
open Source Scalar Comparison

def request (x : Int) : Request := .call (letters "fee") [.big x]

def client (x : Int) : Client := .ask (request x) .done

theorem named : Named programVersion (.pair 6 7) (letters "fee") := by decide +kernel

theorem typed (x : Int) : Client.Typed programVersion .big (client x) :=
  .ask (.call named signature3.1 (.big x .nil)) (fun _ valid => .done valid)

-- The only candidate needed is 1n. Uniqueness in the certificate
-- identifies this allowed response with the actual response.
theorem accepts (x : Int) : Request.Specifies programVersion (request x) (.big 1) := by
  have verified : Verified programVersion := ⟨source_typed, canonical⟩
  refine ⟨6, 7, Request.resolved verified named, ?_⟩
  exact (allows_iff (args := [.big x]) (x := .big 1) (interpret7 x 1)).mpr (by simp [src7])

theorem trace (x : Int) :
    Client.Trace programVersion (client x) [(request x, .big 1)] (.big 1) :=
  ⟨.big, .big 1, [], rfl, .call named signature3.1 (.big x .nil),
    .big 1 .nil, accepts x, rfl, rfl⟩

theorem exposed_iff (q : Request) :
    Project.exposed projectModules projectEntry q = true ↔
      Project.requestName q = letters "fee" := by
  let surface := projectModules.flatMap fun m => if m.name == projectEntry then m.exports else []
  have parsed : surface = [letters "fee"] := by decide +kernel
  have lookup : Project.exposed projectModules projectEntry q = true ↔
      Project.requestName q ∈ surface := by
    rw [Project.exposed, Project.exposedBy_iff]
    simp [surface, List.mem_flatMap]
  rw [lookup, parsed, List.mem_singleton]

theorem fee (x : Int) :
    Project.runEmitted projectModules emittedModules projectEntry (client x) =
      some ([(request x, .big 1)], .big 1) := by
  apply (project_emission.public_exact project_checked source_unique (typed x)).mpr
  refine ⟨trace x, ?_⟩
  intro step member
  cases List.mem_singleton.mp member
  exact (exposed_iff _).mpr rfl

-- All other names are private at the entry. This includes names exported
-- by dependencies even when a helper is imported directly by main.
theorem reject (q : Request) (hidden : Project.requestName q ≠ letters "fee")
    (resume : Datum → Client) :
    Project.runEmitted projectModules emittedModules projectEntry (.ask q resume) = none :=
  project_emission.hidden resume (Bool.eq_false_iff.mpr fun seen => hidden ((exposed_iff q).mp seen))

theorem magnitude (x : Int) :
    Project.runEmitted projectModules emittedModules projectEntry
      (.ask (.call (letters "magnitude") [.big x]) .done) = none :=
  reject _ (by change letters "magnitude" ≠ letters "fee"; decide +kernel) _

theorem retail (x : Int) :
    Project.runEmitted projectModules emittedModules projectEntry
      (.ask (.call (letters "retail") [.big x]) .done) = none :=
  reject _ (by change letters "retail" ≠ letters "fee"; decide +kernel) _

-- The rest of a client may branch on the reply. The same first step
-- suffices for any continuation, including one that is later rejected.
private theorem resume {allowed : Request → Bool} {answer : Request → Option Datum}
    {q : Request} {x : Datum}
    (step : Project.runWith allowed answer (.ask q .done) = some ([(q, x)], x))
    (next : Datum → Client) :
    Project.runWith allowed answer (.ask q next) =
      (Project.runWith allowed answer (next x)).map fun (vs, y) => ((q, x) :: vs, y) := by
  rw [Project.runWith] at step ⊢
  obtain ⟨_, visible, step⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨y, result, step⟩ := Option.bind_eq_some_iff.mp step
  simp [Project.runWith] at step
  subst y
  simp only [visible, result, Option.bind_eq_bind, Option.bind_some]
  cases Project.runWith allowed answer (next x) <;> rfl

theorem fee_step (x : Int) (next : Datum → Client) :
    Project.runEmitted projectModules emittedModules projectEntry (.ask (request x) next) =
      (Project.runEmitted projectModules emittedModules projectEntry (next (.big 1))).map
        fun (vs, y) => ((request x, .big 1) :: vs, y) :=
  resume (fee x) next

theorem reject_after_fee (x : Int) (q : Request)
    (hidden : Project.requestName q ≠ letters "fee") (next : Datum → Client) :
    Project.runEmitted projectModules emittedModules projectEntry
      (.ask (request x) fun _ => .ask q next) = none := by
  rw [fee_step, reject q hidden next]
  rfl

-- Accumulate actual replies for a list of inputs. Every call contributes
-- exactly one unit, and the history retains the input order and duplicates.
def accumulate : List Int → Int → Client
  | [], total => .done (.big total)
  | x :: xs, total => .ask (request x) fun
      | .big y => accumulate xs (total + y)
      | other => .done other

theorem fees (xs : List Int) (total : Int) :
    Project.runEmitted projectModules emittedModules projectEntry (accumulate xs total) =
      some (xs.map (fun x => (request x, .big 1)), .big (total + xs.length)) := by
  induction xs generalizing total with
  | nil =>
    simp only [accumulate, List.map_nil, List.length_nil, Int.natCast_zero, Int.add_zero]
    rfl
  | cons x xs ih =>
    rw [accumulate, fee_step]
    simp only [ih, List.map_cons, List.length_cons, Int.natCast_succ, Option.map_some,
      Int.add_assoc, Int.add_comm 1]

end Example.Fee
