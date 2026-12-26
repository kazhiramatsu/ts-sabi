import ScalarSyntax
import Judgment
import BigBits
import NumberBits
import BigPower

/- An independent typed interpretation of the scalar expression tree.
   A term depends on an environment ρ. Extending ρ with a local variable
   stores the value returned by its initializer, even if the name is never
   used. Ill-typed operations fail during construction of the term. -/
namespace Source.Scalar
open Primitive

inductive Typed (ρ : Type) where
  | big (term : ρ → Term Int)
  | bool (term : ρ → Term Bool)
  | str (term : ρ → Term (List UInt16))
  | num (term : ρ → Term JSNumber)
  | union (domain : Domain) (term : ρ → Term Value)
  | array (element : Element) (term : ρ → Term (List element.carrier))
  | record (schema : Schema) (term : ρ → Term schema.Payload)

variable {ρ σ α : Type}

def Typed.kind : Typed ρ → Kind
  | .big _ => .big
  | .bool _ => .bool
  | .str _ => .str
  | .num _ => .num
  | .union d _ => .union d
  | .array e _ => .array e
  | .record s _ => .record s

def Typed.reindex (f : σ → ρ) : Typed ρ → Typed σ
  | .big a => .big (a ∘ f)
  | .bool a => .bool (a ∘ f)
  | .str a => .str (a ∘ f)
  | .num a => .num (a ∘ f)
  | .union d a => .union d (a ∘ f)
  | .array e a => .array e (a ∘ f)
  | .record s a => .record s (a ∘ f)

def Typed.close (init : ρ → Term α) : Typed (ρ × α) → Typed ρ
  | .big a => .big fun x => Term.bind (init x) (fun v => a (x, v))
  | .bool a => .bool fun x => Term.bind (init x) (fun v => a (x, v))
  | .str a => .str fun x => Term.bind (init x) (fun v => a (x, v))
  | .num a => .num fun x => Term.bind (init x) (fun v => a (x, v))
  | .union d a => .union d fun x => Term.bind (init x) (fun v => a (x, v))
  | .array e a => .array e fun x => Term.bind (init x) (fun v => a (x, v))
  | .record s a => .record s fun x => Term.bind (init x) (fun v => a (x, v))

def Typed.observe (x : ρ) : Typed ρ → Except Fault Datum
  | .big a => (a x).execute.map Datum.big
  | .bool a => (a x).execute.map Datum.bool
  | .str a => (a x).execute.map Datum.str
  | .num a => (a x).execute.map Datum.num
  | .union _ a => (a x).execute.map Datum.union
  | .array e a => (a x).execute.map (Datum.array e)
  | .record s a => (a x).execute.map (Datum.record s)

theorem reindex_observe (f : σ → ρ) (e : Typed ρ) (s : σ) :
    (e.reindex f).observe s = e.observe (f s) := by
  cases e <;> rfl

theorem close_observe (init : ρ → Term α) (body : Typed (ρ × α)) (x : ρ) :
    (Typed.close init body).observe x =
      (init x).execute.bind (fun v => body.observe (x, v)) := by
  cases body <;> simp only [Typed.close, Typed.observe, Term.execute_bind] <;>
    cases (init x).execute <;> rfl

-- A discarded value still runs once, including any fault in its
-- computation. No new name is visible in the second expression.
private def thenTerm (init : ρ → Term α) (next : Typed ρ) :=
  Typed.close init (next.reindex Prod.fst)

def Typed.discard (next : Typed ρ) : Typed ρ → Typed ρ
  | .big t => thenTerm t next
  | .bool t => thenTerm t next
  | .num t => thenTerm t next
  | .str t => thenTerm t next
  | .union _ t => thenTerm t next
  | .array _ t => thenTerm t next
  | .record _ t => thenTerm t next

theorem discard_observe (first next : Typed ρ) (x : ρ) :
    (Typed.discard next first).observe x =
      (first.observe x).bind (fun _ => next.observe x) := by
  cases first <;> simp only [Typed.discard, thenTerm, close_observe, reindex_observe] <;>
    rename_i t <;> simp only [Typed.observe] <;> cases (t x).execute <;> rfl

def Typed.primitive : Typed ρ → Option (Domain × (ρ → Term Value))
  | .big t => some (⟨.big, []⟩, fun s => Term.unary (t s) Value.big)
  | .num t => some (⟨.num, []⟩, fun s => Term.unary (t s) Value.num)
  | .bool t => some (⟨.bool, []⟩, fun s => Term.unary (t s) Value.bool)
  | .str t => some (⟨.str, []⟩, fun s => Term.unary (t s) Value.str)
  | .union d t => some (d, t)
  | .array .. | .record .. => none

def Typed.boxed (x : Typed ρ) : Option (ρ → Term Value) := x.primitive.map Prod.snd

def Element.wrap : (e : Element) → (ρ → Term e.carrier) → Typed ρ
  | .big, t => .big t
  | .num, t => .num t
  | .str, t => .str t
  | .bool, t => .bool t
  | .record s, t => .record s t

def Element.extract : (e : Element) → Typed ρ → Option (ρ → Term e.carrier)
  | .big, .big t => some t
  | .num, .num t => some t
  | .str, .str t => some t
  | .bool, .bool t => some t
  | .record s, .record r t => if h : r = s then some (h ▸ t) else none
  | _, _ => none

theorem Element.extract_wrap (e : Element) (t : ρ → Term e.carrier) :
    e.extract (e.wrap t) = some t := by
  cases e <;> simp [extract, wrap]

def Typed.fromValue (d : Domain) (t : ρ → Term Value) : Typed ρ :=
  match d.tags with
  | [.str] => .str fun s => Term.bind (t s) Term.asText
  | [.num] => .num fun s => Term.bind (t s) Term.asNumber
  | [.bool] => .bool fun s => Term.bind (t s) Term.asBool
  | [.big] => .big fun s => Term.bind (t s) Term.asBig
  | _ => .union d t

private def boundary (k : Kind) (v : Typed ρ) : Option (Typed ρ) :=
  match k, v with
  | .union d, x => do
    let t ← x.boxed
    some (.union d fun s => Term.restrictValue d.tags (t s))
  | .big, .union _ t => some (.big fun s => Term.bind (t s) Term.asBig)
  | .str, .union _ t => some (.str fun s => Term.bind (t s) Term.asText)
  | .bool, .union _ t => some (.bool fun s => Term.bind (t s) Term.asBool)
  | .num, .union _ t => some (.num fun s => Term.bind (t s) Term.asNumber)
  | .record t, .record s x => do
    if s = t then return .record s x
    guard (s.accepts t)
    return .record t fun p => Term.unary (x p) (s.project t)
  | k, x => if k = x.kind then some x else none

def Typed.returned (k : Kind) (x : Typed ρ) : Option (Typed ρ) := do
  let value ← boundary k.runtime x
  if let .labels d := k then
    let .str t := value | none
    return .str fun s => Term.restrictText d.values (t s)
  return value

def Typed.condition : Typed ρ → ρ → Term Bool
  | .bool t => t
  | .big t => fun s => Term.truth (Term.unary (t s) Value.big)
  | .num t => fun s => Term.truth (Term.unary (t s) Value.num)
  | .str t => fun s => Term.truth (Term.unary (t s) Value.str)
  | .union _ t => fun s => Term.truth (t s)
  | .array _ t => fun s => Term.unary (t s) (fun _ => true)
  | .record _ t => fun s => Term.unary (t s) (fun _ => true)

def Typed.branch (c : Typed ρ) : Typed ρ → Typed ρ → Option (Typed ρ)
  | .big x, .big y => some (.big fun s => Term.branch (c.condition s) (x s) (y s))
  | .bool x, .bool y => some (.bool fun s => Term.branch (c.condition s) (x s) (y s))
  | .num x, .num y => some (.num fun s => Term.branch (c.condition s) (x s) (y s))
  | .str x, .str y => some (.str fun s => Term.branch (c.condition s) (x s) (y s))
  | .record a x, .record b y =>
    if h : b = a then
      let ys : ρ → Term a.Payload := h ▸ y
      some (.record a fun s => Term.branch (c.condition s) (x s) (ys s))
    else none
  | .array e x, .array f y =>
    if h : f = e then
      let ys : ρ → Term (List e.carrier) := h ▸ y
      some (.array e fun s => Term.branch (c.condition s) (x s) (ys s))
    else none
  | x, y => do
    let (a, l) ← x.primitive
    let (b, r) ← y.primitive
    let d ← Domain.select (fun t => a.tags.contains t || b.tags.contains t)
    let t := fun s => Term.branch (c.condition s) (l s) (r s)
    if x.kind = y.kind then return .union d t
    return fromValue d t

def Typed.logical (andOp : Bool) (x y : Typed ρ) : Option (Typed ρ) := do
  if let .bool l := x then
    if let .bool r := y then
      return .bool fun s => if andOp then Term.andThen (l s) (r s) else Term.orElse (l s) (r s)
  if let .record _ lhs := x then
    return if andOp then Typed.close lhs (y.reindex Prod.fst) else x
  if let .array _ lhs := x then
    return if andOp then Typed.close lhs (y.reindex Prod.fst) else x
  let (a, l) ← x.primitive
  let (b, r) ← y.primitive
  let left := a.tags
  let proceed := left.any fun a => canTest a andOp
  let d ← Domain.select fun a =>
    (left.contains a && canTest a (!andOp)) || (proceed && b.tags.contains a)
  return fromValue d fun s => Term.logical andOp (l s) (r s)

def Typed.coalesce (x y : Typed ρ) : Option (Typed ρ) := do
  let nullish := fun (a : Atom) => a == .null || a == .undef
  let (a, l) ← x.primitive
  let (b, r) ← y.primitive
  let left := a.tags
  let d ← Domain.select fun a =>
    (left.contains a && !nullish a) || (left.any nullish && b.tags.contains a)
  return fromValue d fun s => Term.coalesce (l s) (r s)

def Typed.neg : Typed ρ → Option (Typed ρ)
  | .big t => some (.big fun s => Term.unary (t s) Int.neg)
  | .num t => some (.num fun s => Term.unary (t s) JSNumber.neg)
  | _ => none

def Typed.bitNot : Typed ρ → Option (Typed ρ)
  | .big t => some (.big fun s => Term.unary (t s) JSBigInt.complement)
  | .num t => some (.num fun s => Term.unary (t s) JSNumber.bitNot)
  | _ => none

private def both (x : ρ → Term α) (y : ρ → Term α) {β : Type} (f : α → α → β) :
    ρ → Term β := fun s => Term.binary (x s) (y s) f

def binary (op : Binary) : Typed ρ → Typed ρ → Option (Typed ρ)
  | .bool x, .bool y =>
    match op with
    | .andOp => some (.bool fun s => Term.andThen (x s) (y s))
    | .orOp => some (.bool fun s => Term.orElse (x s) (y s))
    | .eq => some (.bool (both x y (· == ·)))
    | .ne => some (.bool (both x y (· != ·)))
    | _ => none
  | .big x, .big y =>
    match op with
    | .add => some (.big (both x y (· + ·)))
    | .sub => some (.big (both x y (· - ·)))
    | .mul => some (.big (both x y (· * ·)))
    | .power => some (.big fun s => Term.power (x s) (y s))
    | .bitAnd => some (.big (both x y JSBigInt.band))
    | .bitOr => some (.big (both x y JSBigInt.bor))
    | .bitXor => some (.big (both x y JSBigInt.bxor))
    | .shl => some (.big fun s => Term.shl (x s) (y s))
    | .shr => some (.big fun s => Term.shr (x s) (y s))
    | .div => some (.big fun s => Term.withDivisor (x s) (y s) BigDivision.quot)
    | .rem => some (.big fun s => Term.withDivisor (x s) (y s) BigDivision.rem)
    | .eq => some (.bool (both x y (· == ·)))
    | .ne => some (.bool (both x y (· != ·)))
    | .lt => some (.bool (both x y (fun a b => decide (a < b))))
    | .le => some (.bool (both x y (fun a b => decide (a ≤ b))))
    | .gt => some (.bool (both x y (fun a b => decide (a > b))))
    | .ge => some (.bool (both x y (fun a b => decide (a ≥ b))))
    | _ => none
  | .str x, .str y =>
    match op with
    | .add => some (.str fun p => Term.concatText (x p) (y p))
    | .eq => some (.bool (both x y (· == ·)))
    | .ne => some (.bool (both x y (· != ·)))
    | .lt => some (.bool (both x y (fun a b => decide (a < b))))
    | .le => some (.bool (both x y (fun a b => decide (a ≤ b))))
    | .gt => some (.bool (both x y (fun a b => decide (a > b))))
    | .ge => some (.bool (both x y (fun a b => decide (a ≥ b))))
    | _ => none
  | .num x, .num y =>
    match op with
    | .add => some (.num (both x y JSNumber.add))
    | .sub => some (.num (both x y JSNumber.sub))
    | .mul => some (.num (both x y JSNumber.mul))
    | .div => some (.num (both x y JSNumber.div))
    | .rem => some (.num (both x y JSNumber.rem))
    | .bitAnd => some (.num (both x y JSNumber.bitAnd))
    | .bitOr => some (.num (both x y JSNumber.bitOr))
    | .bitXor => some (.num (both x y JSNumber.bitXor))
    | .shl => some (.num (both x y JSNumber.shl))
    | .shr => some (.num (both x y JSNumber.shr))
    | .ushr => some (.num (both x y JSNumber.ushr))
    | .eq => some (.bool (both x y JSNumber.eq))
    | .ne => some (.bool (both x y (fun a b => !(JSNumber.eq a b))))
    | .lt => some (.bool (both x y JSNumber.lt))
    | .le => some (.bool (both x y JSNumber.le))
    | .gt => some (.bool (both x y (fun a b => JSNumber.lt b a)))
    | .ge => some (.bool (both x y (fun a b => JSNumber.le b a)))
    | _ => none
  | x, y =>
    match op with
    | .eq => do some (.bool (both (← x.boxed) (← y.boxed) Value.same))
    | .ne => do some (.bool (both (← x.boxed) (← y.boxed) (fun a b => !(Value.same a b))))
    | _ => none

-- The index argument of every is only available as an array/string
-- subscript. Keeping it separate prevents treating an index as a value.
structure Env (ρ : Type) where
  vars : List Nat → Option (Typed ρ)
  position : List Nat → Option (ρ → Nat) := fun _ => none
  -- A counted loop exposes the element only at its exact receiver and
  -- index binding. The index itself need not be a value in scope.
  current : List Nat → List Nat → Option (Typed ρ) := fun _ _ => none
  -- An observation filters the possible shapes of a binding without
  -- changing its payload or the type used at function boundaries.
  candidates : List Nat → List Structural.Shape → List Structural.Shape := fun _ rows => rows

instance : CoeFun (Env ρ) (fun _ => List Nat → Option (Typed ρ)) := ⟨Env.vars⟩

def Env.plain (f : List Nat → Option (Typed ρ)) : Env ρ := { vars := f }

def Env.reindex (env : Env ρ) (f : σ → ρ) : Env σ where
  vars key := (env key).map (Typed.reindex f)
  position key := (env.position key).map (· ∘ f)
  current xs i := (env.current xs i).map (Typed.reindex f)
  candidates := env.candidates

def push (env : Env ρ) (name : List Nat) (v : Typed (ρ × α)) : Env (ρ × α) where
  vars key := if key = name then some v else (env key).map (Typed.reindex Prod.fst)
  position key := if key = name then none else (env.position key).map (· ∘ Prod.fst)
  current xs i := if name = xs ∨ name = i then none
    else (env.current xs i).map (Typed.reindex Prod.fst)
  candidates key rows := if key = name then rows else env.candidates key rows

def Env.withIndex (env : Env ρ) (name : List Nat) : Env (ρ × Nat) where
  vars key := if key = name then none else (env key).map (Typed.reindex Prod.fst)
  position key := if key = name then some Prod.snd else (env.position key).map (· ∘ Prod.fst)
  current xs i := if name = xs ∨ name = i then none
    else (env.current xs i).map (Typed.reindex Prod.fst)
  candidates key rows := if key = name then rows else env.candidates key rows

theorem Env.index_visible (env : Env ρ) (name : List Nat) :
    (env.withIndex name).position name = some Prod.snd ∧
    (env.withIndex name) name = none := by
  simp [withIndex]

theorem Env.pushed_position (env : Env ρ) (name key : List Nat)
    (v : Typed (ρ × α)) (different : key ≠ name) :
    (push env name v).position key = (env.position key).map (· ∘ Prod.fst) := by
  simp [push, different]

end Source.Scalar
