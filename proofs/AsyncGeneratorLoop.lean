import AsyncGeneratorRequest
import AsyncGeneratorYield

/- ECMA-262 (2025) §§14.7.5.7, 7.4.13, 27.6.1.2–3. For a private
   intrinsic generator there is no user hook on acquiring the iterator
   or looking up return. The loop owns the sole reference. Its body
   makes a pure bigint decision. A stop is break, return, or throw.
   No other jobs intervene. Each count names the generator jobs needed
   before the single consumer job for that request. -/
namespace ECMA.AsyncGenerators.Consumer
open Objects Projection
open Generators (Request Reply)

inductive Visit where
  | more (acc : Int)
  | stop (saved : Result)

structure Policy where
  visit : Int → Int → Visit
  finish : Int → Int

abbrev Run := Option (AsyncGenerators.State × Result)

def terminal (s : AsyncGenerators.State) (result : Result) : List Nat → Run
  | [] => some (s,result)
  | _ => none

def close (s : AsyncGenerators.State) (saved : Result) : List Nat → Run
  | [n] => do
    let (t,out) ← ask s (.return .undef) n
    return (t,afterClose saved out)
  | _ => none

def loop (policy : Policy) (acc : Int) (s : AsyncGenerators.State) : List Nat → Run
  | [] => none
  | n :: rest => do
    let (t,out) ← ask s (.next .undef) n
    match ← inspect t.world.heap out with
    | .error reason => terminal t (.error reason) rest
    | .ok none => terminal t (.ok (policy.finish acc)) rest
    | .ok (some (.prim (.big v))) =>
      match policy.visit acc v with
      | .more next => loop policy next t rest
      | .stop saved => close t saved rest
    | .ok (some _) => none

-- The symbolic interpreter works on the synchronous projection. It
-- handles precisely one return on early exit, even if the finalizer's
-- response still has done=false. A rejected next never calls return.
def closing (saved : Result) : Generators.Body → Option Result
  | .finish e => some (closedResult saved e.reply)
  | .pause _ _ => some saved
  | .action _ _ => none

def evaluate (policy : Policy) (acc : Int) : Generators.Body → Option Result
  | .finish (.raised e) => some (.error e)
  | .finish _ => some (.ok (policy.finish acc))
  | .pause (.prim (.big v)) k =>
    match policy.visit acc v with
    | .more next => evaluate policy next (k (.next .undef))
    | .stop saved => closing saved (k (.return .undef))
  | _ => none

section
variable {s t u : AsyncGenerators.State} {a b : Result} {ns ms : List Nat}
    {sync : Generators.State} {q : List Entry} {body : Generators.Body} {policy : Policy}
    {xs : List Int} {normal : Bool} {acc : Int}

theorem terminal_unique {result : Result} (left : terminal s result ns = some (t,a))
    (right : terminal s result ms = some (u,b)) : ns = ms ∧ t = u ∧ a = b := by
  cases ns <;> cases ms <;> cases left <;> cases right
  exact ⟨rfl,rfl,rfl⟩

theorem close_unique {saved : Result} (left : close s saved ns = some (t,a))
    (right : close s saved ms = some (u,b)) : ns = ms ∧ t = u ∧ a = b := by
  unfold close at left right
  split at left <;> try contradiction
  split at right <;> try contradiction
  obtain ⟨⟨_,_⟩,l,lh⟩ := Option.bind_eq_some_iff.mp left
  obtain ⟨⟨_,_⟩,r,rh⟩ := Option.bind_eq_some_iff.mp right
  obtain ⟨rfl,rfl,rfl⟩ := ask_unique l r
  cases lh
  cases rh
  exact ⟨rfl,rfl,rfl⟩

theorem loop_unique (left : loop policy acc s ns = some (t,a))
    (right : loop policy acc s ms = some (u,b)) : ns = ms ∧ t = u ∧ a = b := by
  induction ns generalizing ms s acc with
  | nil => contradiction
  | cons n ns ih =>
    cases ms with
    | nil => contradiction
    | cons m ms =>
      rw [loop] at left right
      obtain ⟨⟨_,_⟩,l,left⟩ := Option.bind_eq_some_iff.mp left
      obtain ⟨⟨_,_⟩,r,right⟩ := Option.bind_eq_some_iff.mp right
      obtain ⟨rfl,rfl,rfl⟩ := ask_unique l r
      obtain ⟨_,read,left⟩ := Option.bind_eq_some_iff.mp left
      obtain ⟨_,same,right⟩ := Option.bind_eq_some_iff.mp right
      cases Option.some.inj (read.symm.trans same)
      suffices ns = ms ∧ t = u ∧ a = b from ⟨congrArg (n :: ·) this.1,this.2⟩
      split at left <;> simp only [*] at right
      · exact terminal_unique left right
      · exact terminal_unique left right
      · split at left <;> simp only [*] at right
        · exact ih left right
        · exact close_unique left right
      · contradiction

theorem close_total (bound : Generators.Yields.Bounded body xs normal) (active : Session q s sync)
    (atBody : entered sync (.return .undef) = body) (saved : Result) :
    ∃ n t next result, Session q t next ∧ close s saved [n] = some (t,result) ∧
      closing saved body = some result := by
  have rule := entered_eq active.aligned.idle (.return .undef) baseHeap
  rw [atBody] at rule
  cases bound with
  | finish =>
    obtain ⟨n,t,out,later,answer⟩ := active.replay .ret rule
    refine ⟨n,t,_,_,later,?_,rfl⟩
    simp [close,Val.undef,answer.ask_eq later,answer.describes.close_eq]
  | pause =>
    obtain ⟨n,t,out,later,answer⟩ := active.replay .ret rule
    refine ⟨n,t,_,_,later,?_,rfl⟩
    simp [close,Val.undef,answer.ask_eq later,answer.describes.close_eq,closedResult]

theorem loop_total (bound : Generators.Yields.Bounded body xs normal) (active : Session q s sync)
    (atBody : entered sync (.next .undef) = body) (policy : Policy) (acc : Int) :
    ∃ ns t next result, Session q t next ∧ loop policy acc s ns = some (t,result) ∧
      evaluate policy acc body = some result := by
  induction bound generalizing s sync acc with
  | @finish e _ _ _ =>
    have rule := entered_eq active.aligned.idle (.next .undef) baseHeap
    rw [atBody] at rule
    obtain ⟨n,t,out,later,answer⟩ := active.replay .next rule
    cases e <;> refine ⟨[n],t,_,_,later,?_,rfl⟩ <;>
      simp [loop,Val.undef,answer.ask_eq later,answer.describes.inspect_eq,classify,
        Generators.Exit.reply,terminal]
  | @pause v _ _ k _ _ all ih =>
    have rule := entered_eq active.aligned.idle (.next .undef) baseHeap
    rw [atBody] at rule
    obtain ⟨n,t,out,later,answer⟩ := active.replay .next rule
    cases decision : policy.visit acc v with
    | more next =>
      obtain ⟨ns,u,_,result,done,ran,computed⟩ := ih (.next .undef) later rfl next
      refine ⟨n :: ns,u,_,result,done,?_,?_⟩
      · rw [loop]
        simp only [Val.undef,answer.ask_eq later,answer.describes.inspect_eq,Option.bind_eq_bind,
          Option.bind_some,classify,Val.big,decision]
        exact ran
      · simp [Val.big,evaluate,decision,computed]
    | stop saved =>
      obtain ⟨m,u,_,result,done,ran,computed⟩ :=
        close_total (all (.return .undef)) later rfl saved
      refine ⟨[n,m],u,_,result,done,?_,?_⟩
      · rw [loop]
        simp only [Val.undef,answer.ask_eq later,answer.describes.inspect_eq,Option.bind_eq_bind,
          Option.bind_some,classify,Val.big,decision]
        exact ran
      · simp [Val.big,evaluate,decision,computed]

end
end ECMA.AsyncGenerators.Consumer
