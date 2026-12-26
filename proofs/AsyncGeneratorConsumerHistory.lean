import AsyncGeneratorConsumerLaws

/- Recover the consumer's actual request and response history. A normal
   loop asks for all values and one terminal result. Early exit requests
   exactly one return, even when that response itself is another yield.
   This last value is never fed into the loop accumulator. -/
namespace ECMA.AsyncGenerators.Consumer
open Objects Projection
open Generators (Request Reply Exit)
open Generators.Yields (Full reply canonical summary summarize)

def calls (s : AsyncGenerators.State) := s.history.map fun r => r.entry.request
def replies (s : AsyncGenerators.State) := s.history.map Response.reply

inductive Route (policy : Policy) : Int → List Int → List Request → List Reply → Result → Prop
  | done : Route policy acc [] [.next .undef] [.ok ⟨v,true⟩] (.ok (policy.finish acc))
  | reject : Route policy acc [] [.next .undef] [.error reason] (.error reason)
  | more (decision : policy.visit acc x = .more next)
      (tail : Route policy next xs qs rs result) :
      Route policy acc (x :: xs) (.next .undef :: qs) (reply x :: rs) result
  | stop (decision : policy.visit acc x = .stop saved) :
      Route policy acc (x :: xs) [.next .undef,.return .undef] [reply x,last]
        (closedResult saved last)

structure Trace (s t : AsyncGenerators.State) (counts : List Nat)
    (qs : List Request) (rs : List Reply) : Prop where
  length : counts.length = qs.length
  called : calls t = calls s ++ qs
  delivered : replies t = replies s ++ rs

section
variable {s t u : AsyncGenerators.State} {policy : Policy} {acc : Int} {xs : List Int}
    {qs : List Request} {rs : List Reply} {result : Result} {counts : List Nat}
    {sync : Generators.State} {q : List Entry} {b : Generators.Body} {normal : Bool}
    {req : Request} {n : Nat} {out : Promises.Outcome} {r : Reply}

theorem Answer.trace (record : Answer s t req n out r) : Trace s t [n] [req] [r] := by
  refine ⟨rfl,?_,?_⟩ <;> simp [calls,replies,record.recorded,Closed.inserted]

theorem Trace.prepend (trace : Trace t u counts qs rs) (record : Answer s t req n out r) :
    Trace s u (n :: counts) (req :: qs) (r :: rs) := by
  refine ⟨by simp [trace.length],?_,?_⟩
  · simp [trace.called,record.trace.called]
  · simp [trace.delivered,record.trace.delivered]

theorem route_total (full : Full b xs normal) (active : Session q s sync)
    (atBody : entered sync (.next .undef) = b) (policy : Policy) (acc : Int) :
    ∃ counts t next result qs rs, Session q t next ∧ loop policy acc s counts = some (t,result) ∧
      Trace s t counts qs rs ∧ Route policy acc xs qs rs result := by
  induction full generalizing s sync acc with
  | @finish e =>
    have rule := entered_eq active.aligned.idle (.next .undef) baseHeap
    rw [atBody] at rule
    obtain ⟨n,t,out,later,answer⟩ := active.replay .next rule
    cases e with
    | normal | returned =>
      refine ⟨[n],t,_,_,_,_,later,?_,answer.trace,.done⟩
      simp [loop,Val.undef,answer.ask_eq later,answer.describes.inspect_eq,classify,
        Generators.Exit.reply,terminal]
    | raised =>
      refine ⟨[n],t,_,_,_,_,later,?_,answer.trace,.reject⟩
      simp [loop,Val.undef,answer.ask_eq later,answer.describes.inspect_eq,classify,
        Generators.Exit.reply,terminal]
  | @pause k _ _ v _ ih =>
    have rule := entered_eq active.aligned.idle (.next .undef) baseHeap
    rw [atBody] at rule
    obtain ⟨n,t,out,later,answer⟩ := active.replay .next rule
    cases decision : policy.visit acc v with
    | more next =>
      obtain ⟨ns,u,_,result,_,_,done,ran,trace,route⟩ := ih later rfl next
      refine ⟨n :: ns,u,_,result,_,_,done,?_,trace.prepend answer,.more decision route⟩
      rw [loop]
      simp only [Val.undef,answer.ask_eq later,answer.describes.inspect_eq,Option.bind_eq_bind,
        Option.bind_some,classify,Val.big,decision]
      exact ran
    | stop saved =>
      obtain ⟨m,u,_,_,last,done,closing,_⟩ := later.total (req := .return .undef) .ret
      refine ⟨[n,m],u,_,_,_,_,done,?_,closing.trace.prepend answer,.stop decision⟩
      rw [loop]
      simp only [Val.undef,answer.ask_eq later,answer.describes.inspect_eq,Option.bind_eq_bind,
        Option.bind_some,classify,Val.big,decision]
      rw [close,closing.ask_eq done]
      simp [closing.describes.close_eq]

theorem Route.shape (route : Route policy acc xs qs rs result) :
    (qs = canonical xs ∧ ∃ e : Exit, rs = xs.map reply ++ [e.reply]) ∨
    (∃ n last, 0 < n ∧ n ≤ xs.length ∧
      qs = List.replicate n (.next .undef) ++ [.return .undef] ∧
      rs = (xs.take n).map reply ++ [last]) := by
  induction route with
  | @done _ v => exact .inl ⟨rfl,.returned v,rfl⟩
  | @reject _ reason => exact .inl ⟨rfl,.raised reason,rfl⟩
  | stop => exact .inr ⟨1,_,Nat.zero_lt_succ _,Nat.succ_le_succ (Nat.zero_le _),rfl,rfl⟩
  | more _ _ ih =>
    rcases ih with ⟨rfl,e,rfl⟩ | ⟨n,last,_,le,rfl,rfl⟩
    · exact .inl ⟨by simp [canonical,List.replicate_succ],e,rfl⟩
    · exact .inr ⟨n+1,last,Nat.zero_lt_succ _,Nat.succ_le_succ le,
        by rw [List.replicate_succ,List.cons_append],by simp⟩

def finalResult (finish : Int → Int) (acc : Int) : Exit → Result
  | .raised reason => .error reason
  | _ => .ok (finish acc)

theorem Route.fold (route : Route policy acc xs qs rs result) {update : Int → Int → Int}
    (keep : ∀ a y, policy.visit a y = .more (update a y)) :
    qs = canonical xs ∧ ∃ e : Exit, rs = xs.map reply ++ [e.reply] ∧
      result = finalResult policy.finish (xs.foldl update acc) e := by
  induction route with
  | @done _ v => exact ⟨rfl,.returned v,rfl,rfl⟩
  | @reject _ reason => exact ⟨rfl,.raised reason,rfl,rfl⟩
  | stop decision => rw [keep] at decision; contradiction
  | more decision _ ih =>
    obtain ⟨rfl,e,rfl,outcome⟩ := ih
    rw [keep] at decision
    cases decision
    exact ⟨by simp [canonical,List.replicate_succ],e,rfl,outcome⟩

theorem Route.sum (route : Route policy acc xs qs rs result)
    (take : ∀ a y, policy.visit a y = .more (a+y)) (finish : policy.finish = id) :
    qs = canonical xs ∧ ∃ e : Exit, rs = xs.map reply ++ [e.reply] ∧
      result = finalResult id (acc + xs.sum) e := by
  have plus : xs.foldl (· + ·) acc = acc + xs.sum := by
    clear route
    induction xs generalizing acc with
    | nil => simp
    | cons n xs ih => simp [ih,Int.add_assoc]
  simpa [plus,finish] using route.fold (update := (· + ·)) take

end

def File.generated (f : File) (x : Int) := (summary x (Yields.erase f.producer.code)).values

theorem Corresponds.history {ts js : List Nat} {f : File} (pair : Corresponds ts js f) (x : Int) :
    ∃ counts t result, Execution ts js f x counts t ∧
      Route (f.policy x) (f.init x) (f.generated x) (calls t) (replies t) result ∧
      counts.length = (calls t).length ∧ Settled t (recover (f.fallback x) result) := by
  have full := (summarize (Reader.closed pair.1).1 x .undef).canonical
  rw [Yields.projection_erased] at full
  obtain ⟨counts,state,_,result,qs,rs,later,ran,trace,route⟩ :=
    route_total full (initial_session f.producer.code x) rfl (f.policy x) (f.init x)
  obtain ⟨t,done,settled⟩ := finish_total later (recover (f.fallback x) result)
  have actual : runFile (readJS js) f.name x counts = some t := by
    simp [runFile,pair.2,_root_.guard,execute_eq,ran,done]
  obtain ⟨_,both,_⟩ := pair.exact actual
  have history : t.history = state.history := by
    obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp done
    cases hit
    rfl
  have used : calls t = qs := by rw [calls,history]; exact trace.called
  have returned : replies t = rs := by rw [replies,history]; exact trace.delivered
  exact ⟨counts,t,result,both,by rw [used,returned]; exact route,by rw [used]; exact trace.length,
    settled⟩

end ECMA.AsyncGenerators.Consumer
