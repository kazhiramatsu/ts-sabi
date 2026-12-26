import Outcome
import Division
import Fold
import Quantifiers
import Index
import Switch
import Countdown
import Value

/- A typed embedding with two interpretations. "eval" is ordinary partial
   evaluation with Option. "out" is the representation used for proof
   search and fault reports. Each constructor must prove their agreement.
   The semantics of primitive operations is shared by the interpretations. -/
structure Term (α : Type) where
  eval : Option α
  out : Outcome α
  preserves : out.run = eval

namespace Term
variable {α β γ : Type}

def ret (x : α) : Term α :=
  ⟨some x, Outcome.ret x, Outcome.run_ret x⟩

def fail [Inhabited α] (fault : Fault) : Term α :=
  ⟨none, ⟨default, false, fault⟩, rfl⟩

open Primitive in
@[simp] def asText : Value → Term (List UInt16)
  | .str v => ret v
  | _ => fail .projection
open Primitive in
@[simp] def asBig : Value → Term Int
  | .big v => ret v
  | _ => fail .projection
open Primitive in
@[simp] def asBool : Value → Term Bool
  | .bool v => ret v
  | _ => fail .projection
open Primitive in
@[simp] def asNumber : Value → Term JSNumber
  | .num v => ret v
  | _ => fail .projection

theorem projections (v : Primitive.Value) :
    (asText v).eval = v.asText.run ∧ (asBig v).eval = v.asBig.run ∧
    (asBool v).eval = v.asBool.run ∧ (asNumber v).eval = v.asNumber.run := by
  cases v <;> simp [Outcome.run, ret, fail]

def bind (x : Term α) (k : α → Term β) : Term β :=
  ⟨x.eval.bind (fun v => (k v).eval),
   Outcome.bind x.out (fun v => (k v).out), by
     simp only [Outcome.run_bind, preserves]⟩

def unary (x : Term α) (op : α → β) : Term β :=
  ⟨x.eval.map op, Outcome.unary x.out op, by
     rw [Outcome.run_unary, x.preserves]⟩

def binary (x : Term α) (y : Term β) (op : α → β → γ) : Term γ :=
  ⟨x.eval.bind (fun a => y.eval.map (op a)),
   Outcome.binary x.out y.out op, by
     rw [Outcome.run_binary, x.preserves, y.preserves]⟩

def branch (c : Term Bool) (t e : Term α) : Term α :=
  ⟨c.eval.bind (fun b => if b then t.eval else e.eval),
   Outcome.branch c.out t.out e.out, by
     rw [Outcome.run_branch, c.preserves, t.preserves, e.preserves]⟩

def andThen (x y : Term Bool) : Term Bool :=
  ⟨x.eval.bind (fun b => if b then y.eval else some false),
   Outcome.andThen x.out y.out, by
     rw [Outcome.run_and, x.preserves, y.preserves]⟩

def orElse (x y : Term Bool) : Term Bool :=
  ⟨x.eval.bind (fun b => if b then some true else y.eval),
   Outcome.orElse x.out y.out, by
     rw [Outcome.run_or, x.preserves, y.preserves]⟩

def withDivisor (x y : Term Int) (op : Int → Int → Int) : Term Int :=
  ⟨x.eval.bind (fun a => y.eval.bind (fun b => if b = 0 then none else some (op a b))),
   Outcome.withDivisor x.out y.out op, by
     rw [Outcome.run_divisor, x.preserves, y.preserves]⟩

def restrictText (labels : List (List UInt16)) (x : Term (List UInt16)) :
    Term (List UInt16) :=
  ⟨x.eval.filter (fun v => labels.contains v),
   Outcome.restrictText labels x.out, by
     rw [Outcome.restrictText, Outcome.run_bind, x.preserves]
     cases x.eval <;> simp [Outcome.run, Option.filter]⟩

def atIndex [Inhabited α] (xs : Term (List α)) (i : Nat) : Term α :=
  ⟨xs.eval.bind (fun vs => vs[i]?), Outcome.atIndex xs.out i, by
     rw [Outcome.run_index, xs.preserves]⟩

def fromEnd [Inhabited α] (xs : Term (List α)) (k : Nat) : Term α :=
  ⟨xs.eval.bind (fun vs => if k ≤ vs.length then vs[vs.length-k]? else none),
   Outcome.fromEnd xs.out k, by rw [Outcome.run_from_end, xs.preserves]⟩

def every (p : α → Term Bool) (xs : List α) : Term Bool :=
  ⟨xs.allM (fun x => (p x).eval), Outcome.every (fun x => (p x).out) xs, by
     simp only [Outcome.run_every, preserves]⟩

def someIn (p : α → Term Bool) (xs : List α) : Term Bool :=
  ⟨xs.anyM (fun x => (p x).eval), Outcome.someIn (fun x => (p x).out) xs, by
     simp only [Outcome.run_someIn, preserves]⟩

def fold (step : α → β → Term α) (initial : α) (xs : List β) : Term α :=
  ⟨xs.foldlM (fun s x => (step s x).eval) initial,
   Outcome.fold (fun s x => (step s x).out) initial xs, by
     simp only [Outcome.run_fold, preserves]⟩

def dispatch (key : Term (List UInt16))
    (arms : List (List UInt16 × Term α)) (fallback : Term α) : Term α :=
  ⟨key.eval.bind (fun k =>
     (((arms.find? (fun arm => k == arm.1)).map Prod.snd).getD fallback).eval),
   Outcome.dispatch key.out (arms.map (fun p => (p.1, p.2.out))) fallback.out, by
     rw [Outcome.run_switch, key.preserves]
     congr 1
     funext k
     simp only [List.find?_map, Function.comp_def, Option.map_map]
     cases arms.find? (fun arm => k == arm.1) <;> simp [preserves]⟩

-- The source recursion follows the literal bigint guard. The lower
-- interpretation uses the natural-number recursor in Countdown.lean.
def descend (base : Int → Term α) (step : Int → Term α → Term α) (n : Int) : Term α :=
  if _ : n ≤ 0 then base n else step n (descend base step (n-1))
termination_by n.toNat
decreasing_by omega

-- In a lowered step only the compiled component of the previous call
-- may be observed. Each concrete recursive body has to establish this.
def previous (p : Outcome α) : Term α := ⟨p.run, p, rfl⟩
@[simp] theorem previous_out (p : Outcome α) : (previous p).out = p := rfl

theorem lower_descend (base : Int → Term α) (step : Int → Term α → Term α)
    (compiled : Int → Outcome α → Outcome α)
    (compatible : ∀ n p, (step n p).out = compiled n p.out) (n : Int) :
    (descend base step n).out = Outcome.descend (fun i => (base i).out) compiled n := by
  induction n using (measure (fun n : Int => n.toNat)).wf.induction with
  | h n ih =>
    rw [descend]
    split
    · rw [Outcome.descend_base _ _ n (by omega)]
    · rw [Outcome.descend_step _ _ n (by omega), compatible,
        ih _ (Outcome.decreases n (by omega))]

def Satisfies (body : Term α) (post : α → Term Bool) : Prop :=
  ∃ r, body.eval = some r ∧ (post r).eval = some true

theorem satisfies_iff (body : Term α) (post : α → Term Bool) :
    Satisfies body post ↔ Outcome.Meets body.out (fun r => (post r).out) := by
  simp only [Satisfies, Outcome.Meets, preserves]

-- Simplify only the selected interpretation. Unfolding both at each bind
-- causes exponential duplication in a chain of expressions.
@[simp] theorem ret_eval (v : α) : (ret v).eval = some v := rfl
@[simp] theorem fail_eval [Inhabited α] (f : Fault) : (fail (α := α) f).eval = none := rfl
@[simp] theorem ret_out (v : α) : (ret v).out = Outcome.ret v := rfl
@[simp] theorem fail_out [Inhabited α] (f : Fault) :
    (fail (α := α) f).out = ⟨default, false, f⟩ := rfl
@[simp] theorem bind_out (x : Term α) (k : α → Term β) :
    (bind x k).out = Outcome.bind x.out (fun v => (k v).out) := rfl
@[simp] theorem unary_out (x : Term α) (op : α → β) :
    (unary x op).out = Outcome.unary x.out op := rfl
@[simp] theorem binary_out (x : Term α) (y : Term β) (op : α → β → γ) :
    (binary x y op).out = Outcome.binary x.out y.out op := rfl
@[simp] theorem branch_out (c : Term Bool) (t e : Term α) :
    (branch c t e).out = Outcome.branch c.out t.out e.out := rfl
@[simp] theorem andThen_out (x y : Term Bool) :
    (andThen x y).out = Outcome.andThen x.out y.out := rfl
@[simp] theorem orElse_out (x y : Term Bool) :
    (orElse x y).out = Outcome.orElse x.out y.out := rfl
@[simp] theorem withDivisor_out (x y : Term Int) (op : Int → Int → Int) :
    (withDivisor x y op).out = Outcome.withDivisor x.out y.out op := rfl
@[simp] theorem restrictText_out (labels : List (List UInt16)) (x : Term (List UInt16)) :
    (restrictText labels x).out = Outcome.restrictText labels x.out := rfl
@[simp] theorem atIndex_out [Inhabited α] (xs : Term (List α)) (i : Nat) :
    (atIndex xs i).out = Outcome.atIndex xs.out i := rfl
@[simp] theorem fromEnd_out [Inhabited α] (xs : Term (List α)) (k : Nat) :
    (fromEnd xs k).out = Outcome.fromEnd xs.out k := rfl
@[simp] theorem every_out (p : α → Term Bool) (xs : List α) :
    (every p xs).out = Outcome.every (fun x => (p x).out) xs := rfl
@[simp] theorem someIn_out (p : α → Term Bool) (xs : List α) :
    (someIn p xs).out = Outcome.someIn (fun x => (p x).out) xs := rfl
@[simp] theorem dispatch_out (key : Term (List UInt16))
    (arms : List (List UInt16 × Term α)) (fallback : Term α) :
    (dispatch key arms fallback).out =
      Outcome.dispatch key.out (arms.map (fun p => (p.1, p.2.out))) fallback.out := rfl

end Term
