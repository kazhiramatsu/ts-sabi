import ScalarRecursion

namespace Source.Scalar
open Primitive

theorem unused_initializer {ρ α : Type} (init : ρ → Term α) (body : Typed ρ) (x : ρ)
    (f : Fault) (fails : (init x).execute = .error f) :
    (Typed.close init (body.reindex Prod.fst)).observe x = .error f := by
  rw [close_observe, fails]
  rfl

def argument : Kind → Datum → Option (Typed Unit)
  | .big, .big n => some (.big fun _ => Term.ret n)
  | .bool, .bool b => some (.bool fun _ => Term.ret b)
  | .str, .str s => some (.str fun _ => Term.ret s)
  | .num, .num x => some (.num fun _ => Term.ret x)
  | .union d, .union x => some (.union d fun _ => Term.ret x)
  | .labels _, .str s => some (.str fun _ => Term.ret s)
  | .record s, .record r v => if s = r then some (.record r fun _ => Term.ret v) else none
  | .array e, .array f xs => if e = f then some (.array f fun _ => Term.ret xs) else none
  | _, _ => none

def parameters : List (List Nat × Kind) → List Datum → Option (Env Unit)
  | [], [] => some (Env.plain fun _ => none)
  | (name, ty) :: rest, value :: inputs => do
    let x ← argument ty value
    let ctx ← parameters rest inputs
    some (Env.plain fun key => if key = name then some x else ctx key)
  | _, _ => none

theorem arity {ps : List (List Nat × Kind)} {inputs : List Datum} {env : Env Unit}
    (h : parameters ps inputs = some env) : ps.length = inputs.length := by
  induction ps generalizing inputs env with
  | nil => cases inputs <;> simp_all [parameters]
  | cons param ps ih =>
    obtain ⟨name, ty⟩ := param
    cases inputs with
    | nil => simp [parameters] at h
    | cons v rest =>
      rw [parameters] at h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ctx, sub, _⟩ := Option.bind_eq_some_iff.mp h
      exact congrArg Nat.succ (ih sub)

def read (text : List Nat) (ds : List Coverage.Decl) (id : Nat) : Option Function := do
  let fs ← library text ds
  functionAt fs ds id

def Function.build (f : Function) (fs : Library) (ds : List Coverage.Decl)
    (name : List Nat) (inputs : List Datum) : Option (Typed Unit) := do
  let env ← parameters f.params inputs
  (f.bodyIn ds name (resolve fs ds ds.length)).build env

-- Only the constructors matter here. Building a term never runs it.
-- The generated certificate checks this choice of eligible declarations.
def sample : Kind → Datum
  | .bool => .bool false
  | .big => .big 0
  | .num => .num .nan
  | .str => .str []
  | .union d => .union (representative d.first)
  | .array e => .array e []
  | .record s => .record s s.sample
  | .labels d => .str d.first

def Function.eligible (f : Function) (fs : Library) (ds : List Coverage.Decl) (name : List Nat) : Bool :=
  (f.build fs ds name (f.params.map fun p => sample p.2)).isSome

def available (fs : Library) (ds : List Coverage.Decl) : List Nat :=
  ds.filterMap fun d => do
    let f ← functionAt fs ds d.id
    guard (f.eligible fs ds d.name)
    some d.id

def invoke (text : List Nat) (ds : List Coverage.Decl) (id : Nat)
    (inputs : List Datum) : Option (Except Fault Datum) := do
  let fs ← library text ds
  let f ← functionAt fs ds id
  let d ← ds.find? (fun d => d.id == id)
  let term ← f.build fs ds d.name inputs
  some (term.observe ())

-- This interpreter consumes the body and the postcondition from the
-- source. Failed parsing and type mismatches yield no verdict at all.
def judge (text : List Nat) (ds : List Coverage.Decl) (body post : Nat)
    (inputs : List Datum) : Option Verdict :=
  match invoke text ds body inputs with
  | none => none
  | some (.error f) => some (.implementation f)
  | some (.ok v) =>
    match invoke text ds post (inputs ++ [v]) with
    | some (.error f) => some (.contract f)
    | some (.ok (.bool b)) => some (if b then .accepted else .rejected)
    | _ => none

variable {α : Type} {text : List Nat} {ds : List Coverage.Decl} {i j : Nat}
  {args : List Datum} {box : α → Datum} {body : Term α} {post : α → Term Bool}

theorem judge_agrees
    (implementation : invoke text ds i args = some (body.execute.map box))
    (spec : ∀ r, invoke text ds j (args ++ [box r]) =
      some ((post r).execute.map Datum.bool)) :
    judge text ds i j args = some (Term.judge body post) := by
  unfold judge Term.judge
  rw [implementation]
  cases body.execute with
  | error => rfl
  | ok r =>
    simp only [Except.map, spec r]
    cases (post r).execute with
    | error => rfl
    | ok b => cases b <;> rfl

theorem satisfies_iff
    (implementation : invoke text ds i args = some (body.execute.map box))
    (spec : ∀ r, invoke text ds j (args ++ [box r]) =
      some ((post r).execute.map Datum.bool)) :
    Term.Satisfies body post ↔ judge text ds i j args = some .accepted := by
  rw [judge_agrees implementation spec, Option.some.injEq, Term.accepted_iff]

end Source.Scalar
