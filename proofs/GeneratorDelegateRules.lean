import GeneratorDelegateLaws

/- Independent derivation rules for ordinary and delegated suspensions. -/
namespace ECMA.GeneratorDelegate
open Objects
open Generators (Request Exit)

def completion : Except Abrupt Branch → Option Completion
  | .ok (.suspended _ _) => none
  | .ok (.value v) => some (.normal v)
  | .ok (.returned v) => some (.returned v)
  | .error err => some (.raised err)

inductive Reaches (host : Host) : Body → Objects.Heap → Segment → Prop where
  | finish : Reaches host (.finish e) h ⟨.exited e, h, []⟩
  | ordinary (first : Generators.Reaches b h ⟨.exited e, h₁, xs⟩)
      (tail : Reaches host (k e) h₁ seg) :
      Reaches host (.plain b k) h (seg.prepend xs)
  | pause (first : Generators.Reaches b h ⟨.yielded v next, h₁, xs⟩) :
      Reaches host (.plain b k) h ⟨.yielded v (fun q => .plain (next q) k), h₁, xs⟩
  | share (first : beginStar host source h = some ⟨h₁,.ok (.suspended c x),xs⟩) :
      Reaches host (.delegate source k) h ⟨.delegated c x k, h₁, xs⟩
  | continueStar (first : beginStar host source h = some ⟨h₁,out,xs⟩)
      (endStar : completion out = some result) (tail : Reaches host (k result) h₁ seg) :
      Reaches host (.delegate source k) h (seg.prepend xs)

inductive Resumes (host : Host) : State → Request → Objects.Heap → Step → Prop where
  | initial (ran : Reaches host b h seg) :
      Resumes host (.suspendedStart b) (.next v) h seg.step
  | initialReturn :
      Resumes host (.suspendedStart b) (.return v) h
        ⟨.completed,h,.ok (.ordinary ⟨v,true⟩),[]⟩
  | initialThrow :
      Resumes host (.suspendedStart b) (.throw v) h
        ⟨.completed,h,.error (.thrown v),[]⟩
  | ordinary (ran : Reaches host (k q) h seg) :
      Resumes host (.suspendedYield k) q h seg.step
  | shared (got : forward host c q h = some ⟨h₁,.ok (.suspended c x),xs⟩) :
      Resumes host (.delegating c k) q h ⟨.delegating c k,h₁,.ok (.shared x),xs⟩
  | continueStar (done : forward host c q h = some ⟨h₁,out,xs⟩)
      (endStar : completion out = some result) (tail : Reaches host (k result) h₁ seg) :
      Resumes host (.delegating c k) q h (seg.prepend xs).step
  | completed :
      Resumes host .completed q h ⟨.completed,h,(Generators.closed q).map .ordinary,[]⟩
  | reentry :
      Resumes host .executing q h ⟨.executing,h,.error (.error .typeError),[]⟩

variable {host : Host} {h h₁ : Objects.Heap} {xs : List Objects.Event}
    {body : Body} {seg : Segment} {phase : State} {req : Request} {response : Step}
    {out : Except Abrupt Branch} {result : Completion}

private theorem completion_none (noneYet : completion out = none) :
    ∃ c x, out = .ok (.suspended c x) := by
  cases out with
  | error => cases noneYet
  | ok br => cases br <;> first | cases noneYet; exact ⟨_,_,rfl⟩ | cases noneYet

private theorem proceed_end (ended : completion out = some result)
    (k : Completion → Body) (evaluate : Completion → Objects.Heap → Option Segment) :
    proceed ⟨h₁,out,xs⟩ k evaluate = (evaluate result h₁).map (Segment.prepend xs) := by
  cases out with
  | error => cases ended; rfl
  | ok br => cases br <;> cases ended <;> rfl

theorem advance_iff : advance host body h = some seg ↔ Reaches host body h seg := by
  constructor
  · induction body generalizing h seg with
    | finish => intro ran; cases ran; exact .finish
    | plain b k ih =>
      intro ran
      rw [advance] at ran
      obtain ⟨⟨boundary,_,_⟩, first, tail⟩ := Option.bind_eq_some_iff.mp ran
      cases boundary with
      | exited e =>
        obtain ⟨_,later,rfl⟩ := Option.map_eq_some_iff.mp tail
        exact .ordinary (Generators.advance_iff.mp first) (ih e later)
      | yielded => cases tail; exact .pause (Generators.advance_iff.mp first)
    | delegate source k ih =>
      intro ran
      rw [advance] at ran
      obtain ⟨⟨_,out,_⟩, first, tail⟩ := Option.bind_eq_some_iff.mp ran
      cases check : completion out with
      | none =>
        obtain ⟨_,_,rfl⟩ := completion_none check
        cases tail
        exact .share first
      | some result =>
        rw [proceed_end check] at tail
        obtain ⟨_,later,rfl⟩ := Option.map_eq_some_iff.mp tail
        exact .continueStar first check (ih result later)
  · intro derivation
    induction derivation with
    | finish => rfl
    | ordinary first _ ih =>
      rw [advance, Generators.advance_iff.mpr first]
      simp only [Option.bind_eq_bind, Option.bind_some, ih, Option.map_some]
    | pause first => rw [advance, Generators.advance_iff.mpr first]; rfl
    | share first => rw [advance, first]; rfl
    | continueStar first ended _ ih =>
      rw [advance, first]
      simp only [Option.bind_eq_bind, Option.bind_some, proceed_end ended, ih, Option.map_some]

theorem resume_iff : resume host phase req h = some response ↔ Resumes host phase req h response := by
  constructor
  · intro ran
    cases phase with
    | suspendedStart b =>
      cases req with
      | next =>
        obtain ⟨_,hit,rfl⟩ := Option.map_eq_some_iff.mp ran
        exact .initial (advance_iff.mp hit)
      | «return» => cases ran; exact .initialReturn
      | throw => cases ran; exact .initialThrow
    | suspendedYield =>
      obtain ⟨_,hit,rfl⟩ := Option.map_eq_some_iff.mp ran
      exact .ordinary (advance_iff.mp hit)
    | delegating c k =>
      rw [resume] at ran
      obtain ⟨⟨_,out,_⟩, first, tail⟩ := Option.bind_eq_some_iff.mp ran
      cases check : completion out with
      | none =>
        obtain ⟨other,x,rfl⟩ := completion_none check
        have same := forward_cursor host c req first
        subst other
        cases tail
        exact .shared first
      | some result =>
        rw [proceed_end check] at tail
        obtain ⟨_,hit,rfl⟩ := Option.map_eq_some_iff.mp tail
        obtain ⟨_,later,rfl⟩ := Option.map_eq_some_iff.mp hit
        exact .continueStar first check (advance_iff.mp later)
    | completed => cases ran; exact .completed
    | executing => cases ran; exact .reentry
  · intro derivation
    cases derivation with
    | initial hit | ordinary hit =>
      exact Option.map_eq_some_iff.mpr ⟨_, advance_iff.mpr hit, rfl⟩
    | shared first => rw [resume, first]; rfl
    | continueStar first ended hit =>
      rw [resume, first]
      simp only [Option.bind_eq_bind, Option.bind_some, proceed_end ended, advance_iff.mpr hit,
        Option.map_some]
    | initialReturn | initialThrow | completed | reentry => rfl

theorem Resumes.unique {other : Step} (first : Resumes host phase req h response)
    (second : Resumes host phase req h other) : response = other :=
  Option.some.inj ((resume_iff.mpr first).symm.trans (resume_iff.mpr second))

def Step.Valid (s : Step) : Prop :=
  match s.state, s.result with
  | .completed, .ok (.ordinary r) => r.done = true
  | .completed, .error _ => True
  | .delegating _ _, .ok (.shared _) => True
  | .suspendedYield _, .ok (.ordinary r) => r.done = false
  | _, _ => False

theorem Segment.valid (seg : Segment) : seg.step.Valid := by
  obtain ⟨signal,_,_⟩ := seg
  cases signal with
  | exited e => cases e <;> trivial
  | yielded | delegated => trivial

theorem Resumes.valid (ran : Resumes host phase req h response) (idle : phase ≠ .executing) :
    response.Valid := by
  cases ran with
  | initial | ordinary | continueStar => exact Segment.valid _
  | completed => cases req <;> trivial
  | initialReturn | initialThrow | shared => trivial
  | reentry => exact absurd rfl idle

variable {c : Cursor} {x : Ref} {arg value : Val} {source : Ref}
    {next : Completion → Body} {err : Abrupt}

theorem initial_input (host : Host) (body : Body) (a b : Val) (h : Objects.Heap) :
    resume host (.suspendedStart body) (.next a) h =
    resume host (.suspendedStart body) (.next b) h := rfl

theorem suspended_identity (ran : forward host c req h = some ⟨h₁,.ok (.suspended c x),xs⟩)
    (next : Completion → Body) :
    resume host (.delegating c next) req h =
      some ⟨.delegating c next,h₁,.ok (.shared x),xs⟩ :=
  resume_iff.mpr (.shared ran)

theorem return_skips (ran : forward host c (.return arg) h = some ⟨h₁,.ok (.returned value),xs⟩)
    (k : Val → Body) :
    resume host (.delegating c (Body.finishStar k)) (.return arg) h =
      some ⟨.completed,h₁,.ok (.ordinary ⟨value,true⟩),xs⟩ := by
  rw [resume, ran]
  simp [proceed, Body.finishStar, advance, Segment.prepend]
  rfl

theorem throw_recovers (ran : forward host c (.throw arg) h = some ⟨h₁,.ok (.value value),xs⟩)
    (k : Val → Body) (later : advance host (k value) h₁ = some seg) :
    resume host (.delegating c (Body.finishStar k)) (.throw arg) h =
      some (seg.prepend xs).step :=
  resume_iff.mpr (.continueStar ran (result := .normal value) rfl (advance_iff.mp later))

theorem abrupt_escapes (ran : forward host c req h = some ⟨h₁,.error err,xs⟩)
    (k : Val → Body) :
    resume host (.delegating c (Body.finishStar k)) req h =
      some ⟨.completed,h₁,.error err,xs⟩ := by
  rw [resume, ran]
  simp [proceed, Body.finishStar, advance, Segment.prepend]
  rfl

theorem finally_waits (paused : beginStar host source h = some ⟨h₁,.ok (.suspended c x),xs⟩)
    (k : Completion → Body) (cleanup : Body) :
    advance host ((Body.delegate source k).tryFinally cleanup) h =
      some ⟨.delegated c x (fun endStar => (k endStar).tryFinally cleanup), h₁, xs⟩ :=
  advance_iff.mpr (.share paused)

theorem drive_length {qs : List Request} {batch : Batch}
    (ran : drive host phase h qs = some batch) : batch.replies.length = qs.length := by
  induction qs generalizing phase h batch with
  | nil => cases ran; rfl
  | cons q qs ih =>
    rw [drive] at ran
    obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_,tail,ran⟩ := Option.bind_eq_some_iff.mp ran
    cases ran
    exact congrArg Nat.succ (ih tail)

end ECMA.GeneratorDelegate
