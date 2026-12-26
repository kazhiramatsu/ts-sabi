import AsyncGeneratorObservation
import AsyncRead
import ObjectDense

/- The wrapper calls the private generator synchronously and returns a
   dense array of each request's promise, in expression evaluation order.
   No await, timer, mutation, observer or feedback into the generator
   occurs during submission. Requests carry bigint values or no next
   argument. The postcondition describes the ordered settlements once
   the closed queue drains. Intermediate pending requests stay observable. -/
namespace ECMA.AsyncGenerators.Queued
open Objects
open AsyncFunctions (Arithmetic)
open Generators (Reply)

inductive Call where
  | next (sent : Option Arithmetic)
  | ret (value : Arithmetic)
  | raise (reason : Arithmetic)
  deriving DecidableEq

def Call.eval (s : Effect.Store) : Call → Generators.Request
  | .next none => .next .undef
  | .next (some n) => .next (.big (n.eval s))
  | .ret n => .return (.big (n.eval s))
  | .raise e => .throw (.big (e.eval s))

theorem Call.basic (s : Effect.Store) (q : Call) : BasicRequest (q.eval s) := by
  cases q with
  | next sent => cases sent <;> exact .next
  | ret => exact .ret
  | raise => exact .raise

inductive Answer where
  | fulfilled (done : Bool) (value : Option Int)
  | rejected (reason : Option Int)
  deriving DecidableEq

def payload : Option Int → Val
  | none => .undef
  | some n => .big n

def Answer.reply : Answer → Reply
  | .fulfilled done value => .ok ⟨payload value,done⟩
  | .rejected reason => .error (.thrown (payload reason))

def readValue : Val → Option (Option Int)
  | .prim .undef => some none
  | .prim (.big n) => some (some n)
  | _ => none

def decode : Reply → Option Answer
  | .ok it => (readValue it.value).map (.fulfilled it.done)
  | .error (.thrown v) => (readValue v).map .rejected
  | _ => none

theorem readValue_iff {v : Val} {n : Option Int} :
    readValue v = some n ↔ v = payload n := by
  constructor
  · intro hit
    unfold readValue at hit
    split at hit <;> cases hit <;> rfl
  · rintro rfl
    cases n <;> rfl

theorem decode_iff {reply : Reply} {answer : Answer} :
    decode reply = some answer ↔ reply = answer.reply := by
  constructor
  · intro hit
    unfold decode at hit
    split at hit
    · obtain ⟨v,read,rfl⟩ := Option.map_eq_some_iff.mp hit
      rw [Answer.reply,← readValue_iff.mp read]
    · obtain ⟨v,read,rfl⟩ := Option.map_eq_some_iff.mp hit
      rw [Answer.reply,← readValue_iff.mp read]
    · contradiction
  · rintro rfl
    cases answer with
    | fulfilled done n | rejected n => cases n <;> rfl

theorem decoded_iff {replies : List Reply} {answers : List Answer} :
    replies.mapM decode = some answers ↔ replies = answers.map Answer.reply := by
  induction replies generalizing answers with
  | nil => cases answers <;> simp
  | cons r rest ih =>
    cases answers with
    | nil => simp [List.mapM_cons,bind,Option.bind_eq_some_iff,pure]
    | cons a tail =>
      simp [List.mapM_cons,bind,Option.bind_eq_some_iff,pure,decode_iff,ih]

inductive Claim where
  | fulfilled (done : Bool) (value : Option Arithmetic)
  | rejected (reason : Option Arithmetic)
  deriving DecidableEq

def Claim.eval (s : Effect.Store) : Claim → Answer
  | .fulfilled done n => .fulfilled done (n.map (·.eval s))
  | .rejected e => .rejected (e.map (·.eval s))

structure File where
  producer : Generators.File
  name : Ident
  param : Ident
  cursor : Ident
  calls : List Call
  postInput : Ident
  postResult : Ident
  post : List Claim
  deriving DecidableEq

def environment (x : Ident) (n : Int) := Effect.put (fun _ => 0) x n

def File.inputs (f : File) (x : Int) :=
  f.calls.map (Call.eval (environment f.param x))

def File.commands (f : File) (x : Int) := (f.inputs x).map Command.request

def File.begin (f : File) (x : Int) := start (lower x .undef f.producer.code) 1

def File.run (f : File) (x : Int) (jobs : Nat) :=
  AsyncGenerators.run {} (f.commands x ++ List.replicate jobs .job) (f.begin x)

-- The pure drive is a summary only. It is related below to executions
-- with actual request promise refs, heap values and pending callbacks.
def File.output (f : File) (x : Int) : Option (List Answer) := do
  let batch ← Generators.drive (f.producer.start x) Projection.baseHeap (f.inputs x)
  batch.replies.mapM decode

def File.required (f : File) (x : Int) :=
  f.post.map (Claim.eval (environment f.postInput x))

def File.judge (f : File) (x : Int) := decide (f.output x = some (f.required x))

def array (refs : List Ref) := Dense.arrayObject none (refs.map Val.ref)

theorem array_index {refs : List Ref} {i : Nat} {p : Ref} (hit : refs[i]? = some p) :
    (array refs).own (.index i) = some (Dense.data (.ref p)) :=
  Dense.array_index _ (by simp [hit])

theorem array_length (refs : List Ref) : (array refs).own Dense.lengthKey = some {
    kind := .data (.prim (.num (.fromBig refs.length))) true,
    enumerable := false,configurable := false } := by
  simpa [array] using Dense.array_length none (refs.map Val.ref)

end ECMA.AsyncGenerators.Queued
