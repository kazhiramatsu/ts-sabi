import AsyncRead

/- Every awaited primitive costs exactly one promise job. The count
   follows the actual continuation, so a skipped catch or untaken branch
   contributes nothing, but a finally block can still suspend. There are
   no external jobs or observers in this closed execution. -/
namespace ECMA.AsyncFunctions.Contracts
open Objects

def waits : Body → Option Nat
  | .finish _ => some 0
  | .wait (.prim (.big n)) k => (waits (k (.ok (.big n)))).map Nat.succ
  | _ => none

theorem counted {b : Body} {e : Exit} (path : Follows b e) :
    ∃ n, waits b = some n ∧ PureRun b n (exitOutcome e.completion) := by
  induction path with
  | finish e =>
    refine ⟨0,rfl,?_⟩
    cases e with
    | normal => exact .normal
    | returned => exact .returned _
    | raised => exact .raised _
  | wait _ ih =>
    obtain ⟨n,found,rest⟩ := ih
    exact ⟨n+1,congrArg (Option.map Nat.succ) found,.wait _ _ rest⟩

theorem advance_append (host : Promises.Host) (n m : Nat) (s : AsyncFunctions.State) :
    advance host (n+m) s = (advance host n s).bind (advance host m) := by
  induction n generalizing s with
  | zero => simp [advance]
  | succ n ih =>
    rw [Nat.succ_add,advance,advance]
    cases step host s with
    | none => rfl
    | some pair =>
      obtain ⟨t,msg⟩ := pair
      cases msg
      · exact ih _
      · rfl

theorem run_append (host : Promises.Host) (b : Body) (n m : Nat) (s : AsyncFunctions.State) :
    run host b (n+m) s = (run host b n s).bind fun p =>
      (advance host m p.2).map (Prod.mk p.1) := by
  unfold run
  cases start host b s with
  | none => rfl
  | some pair =>
    obtain ⟨p,t⟩ := pair
    simp only [Option.bind_eq_bind,Option.bind_some,advance_append]
    cases advance host n t with
    | none => rfl
    | some u =>
      simp only [Option.bind_some,pure]
      cases advance host m u <;> rfl

variable {host : Promises.Host} {b : Body} {n m : Nat} {p : Ref} {s t : AsyncFunctions.State}

theorem no_more (idle : t.world.jobs = []) (pos : 0 < n) : advance host n t = none := by
  cases n with
  | zero => contradiction
  | succ => simp [advance,step,Promises.step,idle]

theorem earlier (ran : run host b n s = some (p,t)) (lt : m < n) :
    ∃ u, run host b m s = some (p,u) ∧ u.world.jobs ≠ [] ∧
      advance host (n-m) u = some t := by
  have whole := run_append host b m (n-m) s
  rw [Nat.add_sub_of_le (Nat.le_of_lt lt),ran] at whole
  obtain ⟨⟨q,u⟩,first,later⟩ := Option.bind_eq_some_iff.mp whole.symm
  obtain ⟨_,rest,eq⟩ := Option.map_eq_some_iff.mp later
  cases eq
  refine ⟨u,first,?_,rest⟩
  intro idle
  rw [no_more idle (Nat.sub_pos_of_lt lt)] at rest
  contradiction

theorem later (ran : run host b n s = some (p,t)) (idle : t.world.jobs = []) (lt : n < m) :
    run host b m s = none := by
  have whole := run_append host b n (m-n) s
  rw [Nat.add_sub_of_le (Nat.le_of_lt lt),ran,Option.bind_some] at whole
  simpa [no_more idle (Nat.sub_pos_of_lt lt) (host := host)] using whole

structure Complete (host : Promises.Host) (body : Body) (n : Nat)
    (t : AsyncFunctions.State) (e : Exit) : Prop where
  count : waits body = some n
  ran : run host body n {} = some (1,t)
  status : t.world.promises 1 = some (.settled (exitOutcome e.completion))
  quiet : t.world.jobs = []

theorem complete (host : Promises.Host) (code : Code) (s : Effect.Store) :
    ∃ n t, Complete host (code.lower s) n t (code.eval s) := by
  obtain ⟨n,count,path⟩ := counted (code.follows s)
  obtain ⟨t,ran,settled,quiet⟩ := pure_run host path
  exact ⟨n,t,count,ran,settled,quiet⟩

theorem Complete.exact {e : Exit} (ok : Complete host b n t e) :
    (∀ m, m < n → ∃ u, run host b m {} = some (1,u) ∧ u.world.jobs ≠ [] ∧
      advance host (n-m) u = some t) ∧
    (∀ m, n < m → run host b m {} = none) :=
  ⟨fun _ lt => earlier ok.ran lt,fun _ lt => later ok.ran ok.quiet lt⟩

theorem Complete.trace {e : Exit} (ok : Complete host b n t e) :
    ∃ jobs, jobs.length = n ∧ Promises.QueueTrace host {} jobs t.world :=
  run_trace ok.ran

theorem Complete.unique {e : Exit} (ok : Complete host b n t e) {u : AsyncFunctions.State}
    (ran : run host b m {} = some (1,u)) (idle : u.world.jobs = []) : n = m ∧ t = u := by
  have count : n = m := by
    by_cases short : m < n
    · obtain ⟨_,also,active,_⟩ := earlier ok.ran short
      rw [ran] at also
      cases also
      contradiction
    by_cases long : n < m
    · rw [later ok.ran ok.quiet long] at ran
      contradiction
    omega
  subst m
  rw [ok.ran] at ran
  cases ran
  exact ⟨rfl,rfl⟩

end ECMA.AsyncFunctions.Contracts
