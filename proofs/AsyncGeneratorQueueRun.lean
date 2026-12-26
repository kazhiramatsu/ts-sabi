import AsyncGeneratorQueue

namespace ECMA.AsyncGenerators.Queued
open Objects
open Projection (Prefix)

def submit : List Generators.Request → AsyncGenerators.State →
    Option (List Ref × AsyncGenerators.State)
  | [],s => some ([],s)
  | req :: rest,s => do
    let (p,t) ← send {} req s
    let (refs,u) ← submit rest t
    return (p :: refs,u)

def File.apply (f : File) (x : Int) := submit (f.inputs x) (f.begin x)

section
variable {s t : AsyncGenerators.State} {refs : List Ref}

theorem submit_eq (qs : List Generators.Request) (s : AsyncGenerators.State) :
    (submit qs s).map Prod.snd = AsyncGenerators.run {} (qs.map Command.request) s := by
  induction qs generalizing s with
  | nil => rfl
  | cons q qs ih =>
    simp only [submit,List.map_cons,AsyncGenerators.run,bind,Option.bind]
    cases send {} q s with
    | none => rfl
    | some pair =>
      obtain ⟨p,u⟩ := pair
      dsimp only
      rw [← ih u]
      cases submit qs u <;> rfl

theorem submit_refs {qs : List Generators.Request} (sent : submit qs s = some (refs,t)) :
    t.refs = s.refs ++ refs ∧ refs.length = qs.length := by
  induction qs generalizing s refs with
  | nil => cases sent; simp
  | cons q qs ih =>
    obtain ⟨⟨p,u⟩,head,sent⟩ := Option.bind_eq_some_iff.mp sent
    obtain ⟨⟨ps,v⟩,tail,sent⟩ := Option.bind_eq_some_iff.mp sent
    cases sent
    obtain ⟨order,size⟩ := ih tail
    simp [order,send_refs head,(send_fifo head).1,size]

theorem append_run (a b : List Command) (s : AsyncGenerators.State) :
    AsyncGenerators.run {} (a ++ b) s =
      (AsyncGenerators.run {} a s >>= AsyncGenerators.run {} b) := by
  induction a generalizing s with
  | nil => rfl
  | cons c a ih =>
    cases c with
    | request req =>
      simp only [List.cons_append,AsyncGenerators.run,Option.bind_eq_bind,Option.bind_assoc]
      cases send {} req s with
      | none => rfl
      | some pair => exact ih pair.2
    | job =>
      simp only [List.cons_append,AsyncGenerators.run,Option.bind_eq_bind,Option.bind_assoc]
      cases step {} s with
      | none => rfl
      | some u => exact ih u

theorem jobs_refs {n : Nat}
    (ran : AsyncGenerators.run {} (List.replicate n .job) s = some t) :
    t.refs = s.refs ∧ ∃ more, t.history = s.history ++ more := by
  obtain ⟨entries,order,fifo⟩ := run_fifo ran
  have empty := Closed.requests_append_jobs [] n
  simp only [List.nil_append] at empty
  rw [empty,requests,List.map_eq_nil_iff] at order
  subst entries
  rw [List.append_nil] at fifo
  have refs := fifo.refs
  obtain ⟨more,history,_⟩ := fifo
  exact ⟨refs,more,history⟩
end

theorem File.submission (f : File) (x : Int) (jobs : Nat) :
    f.run x jobs = (do
      let (_,s) ← f.apply x
      AsyncGenerators.run {} (List.replicate jobs .job) s) := by
  rw [File.run,append_run,File.commands,← submit_eq,File.apply]
  cases submit (f.inputs x) (f.begin x) <;> rfl

theorem File.later (f : File) (x : Int) (n more : Nat) :
    f.run x (n+more) = (f.run x n >>= AsyncGenerators.run {} (List.replicate more .job)) := by
  rw [File.run,File.run,← List.replicate_append_replicate,← List.append_assoc,append_run]

theorem File.requests_eq (f : File) (x : Int) : requests (f.commands x) = f.inputs x := by
  rw [File.commands]
  induction f.inputs x with
  | nil => rfl
  | cons _ _ ih => rw [List.map_cons,requests,ih]

theorem File.basic (f : File) (x : Int) : Closed.Basic (f.commands x) := by
  intro q mem
  rw [f.requests_eq,File.inputs] at mem
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp mem
  exact c.basic _

private theorem requests_length (xs : List Command) : (requests xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [requests]
  | cons c rest ih => cases c <;> simp [requests] <;> omega

-- The submitted commands contain no idle job checks. Therefore the
-- schedule's subsequence is the full list of calls.
theorem File.total (f : File) (x : Int) :
    ∃ n t, f.run x n = some t ∧ Closed.Completed (f.commands x) t := by
  obtain ⟨actual,n,t,schedule,done⟩ := Closed.total (lower_closed x .undef f.producer.code) 1 (f.basic x)
  have kept : actual = f.commands x := by
    apply schedule.sub.eq_of_length_le
    have le := requests_length actual
    rw [schedule.same,f.requests_eq] at le
    simpa [File.commands] using le
  rw [kept] at schedule
  exact ⟨n,t,schedule.whole,done⟩

section
variable {f : File} {x : Int} {n m : Nat} {s t : AsyncGenerators.State}

theorem File.checked (ran : f.run x n = some t) :
    Prefix (f.producer.start x) (f.commands x ++ List.replicate n .job) t := by
  exact Projection.run_prefix f.producer.code x 1
    (fun req mem => f.basic x req (by rw [Closed.requests_append_jobs] at mem; exact mem)) ran

theorem File.submitted (ran : f.run x n = some t) :
    ∃ refs s, f.apply x = some (refs,s) ∧ s.refs = refs ∧ t.refs = refs ∧
      refs.Nodup ∧ refs.length = f.calls.length := by
  have checked := File.checked ran
  rw [f.submission] at ran
  obtain ⟨⟨refs,s⟩,sent,rest⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨order,size⟩ := submit_refs sent
  have same : s.refs = refs := order
  have kept := (jobs_refs rest).1.trans same
  exact ⟨refs,s,sent,same,kept,kept ▸ checked.fresh,by simpa [File.inputs] using size⟩

theorem bound (ran : f.run x n = some t) (quiet : t.world.jobs = [])
    (other : f.run x m = some s) : m ≤ n := by
  by_cases bad : m ≤ n
  · exact bad
  obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ m by omega)
  rw [show m = n + (k+1) by omega,f.later,ran,List.replicate_succ] at other
  simp [AsyncGenerators.run,step,Promises.step,quiet] at other

theorem unique (ran : f.run x n = some t) (quiet : t.world.jobs = [])
    (other : f.run x m = some s) (idle : s.world.jobs = []) : n = m ∧ t = s := by
  obtain rfl := Nat.le_antisymm (bound other idle ran) (bound ran quiet other)
  exact ⟨rfl,Option.some.inj (ran.symm.trans other)⟩

theorem history_prefix (ran : f.run x n = some t) (quiet : t.world.jobs = [])
    (other : f.run x m = some s) : ∃ more, t.history = s.history ++ more := by
  obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le (bound ran quiet other)
  rw [eq,f.later,other] at ran
  exact (jobs_refs ran).2

end
end ECMA.AsyncGenerators.Queued
