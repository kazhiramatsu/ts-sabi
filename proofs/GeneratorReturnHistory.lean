import GeneratorReturn
import GeneratorYieldHistory

/- Relate a source summary to every prefix of next calls. The call
   opening the generator ignores its argument, the next one supplies
   sent, and later calls can pass any values. Repeated next calls after
   completion produce { value: undefined, done: true }. -/
namespace ECMA.Generators.Returns
open Objects

inductive Inputs (sent : Int) : List Request → Prop where
  | none : Inputs sent []
  | first (v : Val) : Inputs sent [.next v]
  | more (v : Val) (rest : List Val) :
      Inputs sent (.next v :: .next (.big sent) :: rest.map .next)

def probe (sent : Int) (values : List Val) : List Request :=
  .next .undef :: .next (.big sent) :: values.tail.map (fun _ => .next .undef)

section
variable {sent : Int} {qs pending : List Request} {values : List Val}

theorem Inputs.take (input : Inputs sent qs) (n : Nat) : Inputs sent (qs.take n) := by
  cases input with
  | none => simp; exact .none
  | first v =>
    cases n
    · exact .none
    · simp; exact .first _
  | more v rest =>
    match n with
    | 0 => exact .none
    | 1 => exact .first _
    | n+2 =>
      simp only [List.take_succ_cons,← List.map_take]
      exact .more _ _

theorem Inputs.left (input : Inputs sent (qs ++ pending)) : Inputs sent qs := by
  simpa using input.take qs.length

theorem probe_inputs (sent : Int) (values : List Val) : Inputs sent (probe sent values) := by
  simpa [probe,List.map_map,Function.comp_def] using
    (Inputs.more (sent := sent) .undef (values.tail.map fun _ => .undef))

theorem probe_length (sent : Int) (nonempty : values ≠ []) :
    (probe sent values).length = values.length+1 := by
  cases values with
  | nil => contradiction
  | cons => simp [probe]

theorem closed_tail (rest : List Val) :
    (rest.map Request.next).map closed = List.replicate rest.length (closed (.next .undef)) := by
  induction rest with
  | nil => rfl
  | cons x xs ih => rw [List.length_cons,List.replicate_succ,List.map_cons,List.map_cons,ih]; rfl

end

section
variable {sent : Int} {b : Body} {t : Trace} {qs : List Request}

def Realizes (b : Body) (h : Heap) (qs : List Request) (t : Trace) :=
  ∃ s, drive (.suspendedStart b) h qs = some ⟨s,h,t.replies qs.length,[]⟩ ∧
    (s = .completed ↔ t.values.length < qs.length)

theorem pause_drive {k : Request → Body} {v : Val} {q : Request} {first : Val}
    (h : Heap) (rest : List Request)
    (tail : Realizes (k q) h (.next .undef :: rest) t) :
    Realizes (.pause v k) h (.next first :: q :: rest) (t.push v) := by
  obtain ⟨s,ran,ended⟩ := tail
  refine ⟨s,?_,?_⟩
  · rw [drive]
    simp only [resume,enter,advance,Option.map_some,Segment.step,Option.bind_eq_bind,Option.bind_some,
      Yields.resumed,ran]
    rfl
  · simpa [Trace.push] using ended

theorem first_drive (v a : Val) (k : Request → Body) (h : Heap) (t : Trace) :
    Realizes (.pause v k) h [.next a] (t.push v) := by
  refine ⟨.suspendedYield k,?_,by simp [Trace.push]⟩
  simp only [List.length_cons,List.length_nil,Trace.push,Trace.replies,replies]
  rfl

theorem Independent.drive (ok : Independent b) (found : collect b = some t)
    (h : Heap) (first : Val) (rest : List Val) :
    Realizes b h (.next first :: rest.map .next) t := by
  induction ok generalizing t first rest with
  | @finish e =>
    cases found
    refine ⟨.completed,?_,by simp⟩
    rw [Generators.drive]
    simp only [resume,enter,advance,Option.map_some,Segment.step,Option.bind_eq_bind,Option.bind_some,
      drive_completed,closed_tail,List.length_cons,List.length_map]
    rfl
  | @pause k v same _ ih =>
    obtain ⟨_,result,rfl⟩ := Option.map_eq_some_iff.mp found
    cases rest with
    | nil => exact first_drive _ _ _ _ _
    | cons next later =>
      rw [List.map_cons]
      apply pause_drive
      rw [same]
      exact ih result _ _

theorem Describes.drive (summary : Describes sent b t) (h : Heap)
    (input : Inputs sent qs) : Realizes b h qs t := by
  cases summary with
  | start ok result =>
    cases input with
    | none => exact ⟨_,rfl,by simp⟩
    | first => exact first_drive _ _ _ _ _
    | more => exact pause_drive _ _ (ok.drive result _ _ _)

theorem Describes.probe_run (summary : Describes sent b t) (h : Heap) :
    Generators.drive (.suspendedStart b) h (probe sent t.values) = some ⟨.completed,h,t.full,[]⟩ := by
  obtain ⟨s,ran,endState⟩ := summary.drive h (probe_inputs sent t.values)
  rw [probe_length sent summary.nonempty,Trace.complete] at ran
  rw [probe_length sent summary.nonempty] at endState
  rw [endState.mpr (Nat.lt_succ_self _)] at ran
  exact ran

theorem Describes.terminal (summary : Describes sent b t) {h : Heap} {batch : Batch}
    (input : Inputs sent qs) (ran : Generators.drive (.suspendedStart b) h qs = some batch)
    (hit : (.ok ⟨.big y,true⟩ : Reply) ∈ batch.replies) : t.exit = .returned (.big y) := by
  obtain ⟨_,actual,_⟩ := summary.drive h input
  cases Option.some.inj (actual.symm.trans ran)
  exact terminal_member _ _ hit

end
end ECMA.Generators.Returns
