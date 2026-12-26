import AsyncGeneratorSchedule
import GeneratorYieldHistory

/- Exact enumeration of yields in completed asynchronous schedules.
   Erasing primitive await in the *summary* leaves the projected
   synchronous body unchanged. Execution continues to run the original
   asynchronous body and settle the native request promises. -/
namespace ECMA.AsyncGenerators.Yields
open Objects Projection ECMA.AsyncGenerators.Closed
open Generators (Request Code Operand Reply)
open Generators.Yields (Summary stable summary observed summarize canonical)

def strip : Operand → Operand
  | .awaited arg => strip arg
  | raw => raw

def erase : Code → Code
  | .done => .done
  | .ret v => .ret (strip v)
  | .retYield v => .retYield (strip v)
  | .raise v => .raise (strip v)
  | .emit v tail => .emit (strip v) (erase tail)
  | .receive name v tail => .receive name (strip v) (erase tail)
  | .branch test yes no tail => .branch (strip test) (erase yes) (erase no) (erase tail)
  | .protect body cleanup tail => .protect (erase body) (erase cleanup) (erase tail)

theorem strip_value (x : Int) (sent : Val) (v : Operand) :
    (strip v).eval x sent = v.eval x sent := by
  induction v <;> simp [strip,Operand.eval, *]

theorem projection_erased (code : Code) (x : Int) (sent : Val) :
    (erase code).body x sent = code.body x sent := by
  induction code generalizing sent <;> simp [erase,Code.body,strip_value, *]

def root (code : Code) (x : Int) : Generators.State :=
  .suspendedStart (code.body x .undef)

def values (t : AsyncGenerators.State) := observed (t.history.map Response.reply)

def probes (xs : List Int) : List Command :=
  (canonical xs).map Command.request

theorem probe_requests (xs : List Int) : requests (probes xs) = canonical xs := by
  unfold probes
  generalize canonical xs = qs
  induction qs <;> simp [requests, *]

theorem probe_basic (xs : List Int) : Basic (probes xs) := by
  intro q mem
  rw [probe_requests,canonical] at mem
  have eq := (List.mem_replicate.mp mem).2
  rw [eq]
  exact .next

section
variable {code : Code} {x : Int} {t : AsyncGenerators.State} {cmds actual : List Command}
    {n : Nat}

theorem projected_values (ok : stable (erase code) = true)
    (projected : Projected (root code x) t) :
    (values t).Sublist ((summary x (erase code)).values.map Val.big) := by
  obtain ⟨_,path,_⟩ := projected.path
  have history := path.history
  rw [root,← projection_erased code x .undef] at history
  exact (summarize ok x .undef).upper.history history

theorem scheduled_prefix (basic : Basic cmds)
    (schedule : Schedule (start (lower x .undef code) 1) cmds actual n t) :
    Prefix (root code x) cmds t := by
  have same : requests (actual ++ List.replicate n .job) = requests cmds := by
    rw [requests_append_jobs,schedule.same]
  have clean : Basic (actual ++ List.replicate n .job) := by
    unfold Basic
    rw [same]
    exact basic
  have prefixRun := run_prefix code x 1 clean schedule.whole
  exact ⟨prefixRun.projection,prefixRun.order.trans same,prefixRun.fresh,prefixRun.delivered,
    prefixRun.pending,prefixRun.drains⟩

theorem canonical_result (ok : stable (erase code) = true)
    (proj : Projected (root code x) t)
    (completed : Completed (probes (summary x (erase code)).values) t) :
    t.phase = .completed ∧ values t = (summary x (erase code)).values.map Val.big := by
  obtain ⟨sync,path,matched⟩ := proj.path
  obtain ⟨e,_,actual⟩ := (summarize ok x .undef).canonical.realized baseHeap
  rw [projection_erased] at actual
  have ran := path.history.drive
  rw [root,completed.ordered,probe_requests,actual] at ran
  have eq := Option.some.inj ran
  have replies := congrArg Generators.Batch.replies eq
  have ended : Generators.State.completed = sync := congrArg Generators.Batch.state eq
  subst sync
  constructor
  · have empty := completed.empty
    generalize t.phase = p at matched empty ⊢
    generalize t.world.jobs = js at matched
    cases matched with
    | done => rfl
    | executing | returning => contradiction
  · unfold values
    change (summary x (erase code)).values.map Generators.Yields.reply ++ [e.reply] =
      t.history.map Response.reply at replies
    rw [← replies]
    exact Generators.Yields.observed_full _ _

-- Interleaving job commands differently can change intermediate prefixes.
-- Once both queues drain all successful and rejected replies agree.
theorem scheduled_unique {left right : List Command} {u : AsyncGenerators.State}
    {first second : List Command} {m : Nat}
    (cleanA : Basic left) (cleanB : Basic right) (same : requests left = requests right)
    (a : Schedule (start (lower x .undef code) 1) left first n t) (doneA : Completed left t)
    (b : Schedule (start (lower x .undef code) 1) right second m u) (doneB : Completed right u) :
    t.history.map Response.reply = u.history.map Response.reply :=
  (scheduled_prefix cleanA a).projection.completed_unique (scheduled_prefix cleanB b).projection
    doneA doneB same

end
end ECMA.AsyncGenerators.Yields
