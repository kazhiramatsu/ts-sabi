import ObjectGraphReplay

/- Reuse the existing affine equality and inequality decision procedure
   on the return expression inferred by symbolic execution. The graph,
   all writes and all observable events continue to be executed by
   ECMA.Objects, independently of this decision procedure. -/
namespace ECMA.Objects.Graph
open Source

abbrev Observation := Locals.Observation

structure File where
  name : Ident
  input : Ident
  bindings : List (Ident × Ref)
  program : Program
  clauses : List Locals.Clause
  deriving DecidableEq

private def affine (v : Script.Linear) : Locals.Expr :=
  .add (.lit v.base) (.scale v.slope .input)

def File.supported (f : File) := f.program.summary.isSome

def File.decision (f : File) : Locals.File :=
  let v := (f.program.summary.map Summary.value).getD (Script.constant 0)
  ⟨f.name, some f.input, .ordinary (.literal none (affine v)), f.clauses⟩

def File.observe (f : File) (x : Int) := f.decision.observe x
def File.holds (f : File) (o : Observation) := f.clauses.all (Locals.Clause.eval o)
def File.verify (f : File) := f.supported && f.decision.verify

def File.counterexample (f : File) :=
  if f.supported then f.decision.counterexample else none

theorem File.verify_iff (f : File) :
    f.verify = true ↔ f.supported = true ∧ ∀ x, f.holds (f.observe x) = true := by
  rw [verify, Bool.and_eq_true, f.decision.verify_iff]
  rfl

theorem File.counterexample_correct {f : File} {o : Observation}
    (hit : f.counterexample = some o) :
    o = f.observe o.input ∧ f.holds o = false := by
  unfold counterexample at hit
  split at hit
  · exact Locals.File.counterexample_correct hit
  · contradiction

theorem File.observation {f : File} {m : Summary} (ok : f.program.summary = some m) (x : Int) :
    f.observe x = ⟨x, Script.number x m.value⟩ := by
  simp only [observe, decision, ok, Option.map_some, Option.getD_some]
  change Locals.Observation.mk x (m.value.base + m.value.slope * x) = _
  rw [Int.mul_comm m.value.slope]
  rfl

theorem File.executed {f : File} (supported : f.supported = true) (x : Int) :
    ∃ out, f.program.execute x = some out ∧ out.result = .ok (f.observe x).result ∧
      Replay.replay (allocate f.program.cells x) out.events = some out.heap ∧
      ∀ r, (out.heap r).ownKeys = (allocate f.program.cells x r).ownKeys ∧
        (out.heap r).proto = (allocate f.program.cells x r).proto := by
  obtain ⟨m, ok⟩ := Option.isSome_iff_exists.mp supported
  refine ⟨m.out x, (Program.exact ok).2 x, ?_, Program.replayed ok x, fun r => ?_⟩
  · rw [File.observation ok]
    rfl
  · exact ⟨(Program.preserved ok x r).1, (Program.preserved ok x r).2.1⟩

end ECMA.Objects.Graph
