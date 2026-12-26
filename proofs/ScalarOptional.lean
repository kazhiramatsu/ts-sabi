import ScalarTerms
import Relative
import Text

/- A continuous optional chain uses a single evaluation of each guarded
   receiver. The continuation encloses property keys and call arguments.
   The ordinary environment remains available at every guarded step. -/
namespace Source.Scalar
open Primitive
variable {ρ : Type}

-- A nullish receiver skips the complete continuation. Projection is
-- checked on every actual path, even with an invalid dynamic payload.
@[simp] def optionalText (receiver : Term Value) (next : JSText.Units → Term Value) :
    Term Value :=
  Term.bind receiver fun v =>
    match v with
    | .null | .undef => Term.ret .undef
    | .str s => next s
    | _ => Term.fail .projection

def Typed.textChain (receiver : Typed ρ) (body : Typed (ρ × JSText.Units)) :
    Option (Typed ρ) := do
  if let .str t := receiver then return .close t body
  let .union domain t := receiver | none
  guard (domain.tags.contains .str &&
    domain.tags.all (fun tag => tag == .str || tag == .null || tag == .undef))
  let (result, k) ← body.primitive
  let out ← Domain.select fun tag => tag == .undef || result.tags.contains tag
  return .union out fun s => optionalText (t s) (fun text => k (s, text))

def unitAtIndex? (text : JSText.Units) (key : JSNumber) : Option JSText.Units :=
  (key.index?.bind fun i => text[i]?).map JSText.unit

end Source.Scalar

@[simp] theorem Source.Scalar.unitAtIndex_zero (s : JSText.Units) :
    unitAtIndex? s (.ord 0) = if s = [] then none else some [s[0]?.getD 0] := by
  rw [unitAtIndex?, show (JSNumber.ord 0).index? = some 0 from by decide +kernel]
  cases s <;> simp [JSText.unit]

@[simp ↓] theorem JSText.map_relative_unit (s : Units) (k : Offset) :
    (Offset.at? s k).map unit =
      if Offset.at? s k = none then none else some [(Offset.at? s k).getD 0] := by
  cases Offset.at? s k <;> rfl

namespace Source.Scalar
open Primitive

-- Naming the conversion exposes a stable simplification rule for
-- chained operations. A missing property is precisely undefined.
def boxOptionalText : Option JSText.Units → Value
  | some s => .str s
  | none => .undef

def optionalUnit {ρ : Type} (x : ρ → Term (Option JSText.Units)) : Typed ρ :=
  .union ⟨.str, [.undef]⟩ fun s => Term.unary (x s) boxOptionalText

@[simp] theorem boxOptionalText_hit (s : JSText.Units) : boxOptionalText (some s) = .str s := rfl
@[simp] theorem boxOptionalText_miss : boxOptionalText none = .undef := rfl
@[simp] theorem boxOptionalText_choice (p : Prop) [Decidable p] (s : JSText.Units) :
    boxOptionalText (if p then some s else none) = if p then .str s else .undef := by
  split <;> rfl
@[simp] theorem boxOptionalText_choice_rev (p : Prop) [Decidable p] (s : JSText.Units) :
    boxOptionalText (if p then none else some s) = if p then .undef else .str s := by
  split <;> rfl
@[simp ↓] theorem nullish_boxOptionalText (x : Term (Option JSText.Units)) :
    (Term.unary x boxOptionalText).out.value.nullish = x.out.value.isNone := by
  change (boxOptionalText x.out.value).nullish = x.out.value.isNone
  cases x.out.value <;> rfl

@[simp ↓] theorem optionalText_str_nullish (s : JSText.Units) (k : JSText.Units → Term Value) :
    (optionalText (Term.ret (.str s)) k).out.value.nullish = (k s).out.value.nullish := by rfl

@[simp ↓] theorem optionalText_some (s : JSText.Units) (k : JSText.Units → Term Value) :
    optionalText (Term.ret (.str s)) k = k s := by rfl

private theorem by_out {x y : Term Value} (h : x.out = y.out) : x = y := by
  rcases x with ⟨a, lhs, ha⟩
  rcases y with ⟨b, rhs, hb⟩
  change lhs = rhs at h
  subst rhs
  subst a
  subst b
  rfl

-- Reduce the inner guard to a test on the unboxed property. The
-- result and failure projections still follow Term.bind exactly.
def applyOptional (x : Term (Option JSText.Units)) (k : JSText.Units → Term Value) :=
  Term.bind x fun v => if v.isNone then Term.ret .undef else k (v.getD [])

@[simp ↓] theorem optionalText_boxed (x : Term (Option JSText.Units))
    (k : JSText.Units → Term Value) :
    optionalText (Term.unary x boxOptionalText) k =
      applyOptional x k := by
  unfold applyOptional
  apply by_out
  simp only [optionalText, Term.bind_out, Term.unary_out, Outcome.unary, Outcome.bind]
  cases x.out.value <;> cases x.out.ok <;> rfl

@[simp ↓] theorem applyOptional_nullish (x : Term (Option JSText.Units)) (k : JSText.Units → Term Value) :
    (applyOptional x k).out.value.nullish =
      if x.out.value.isNone then true else (k (x.out.value.getD [])).out.value.nullish := by
  rw [applyOptional, Term.bind_out, Outcome.bind]
  cases x.out.value <;> rfl

@[simp] theorem applyOptional_value (x : Term (Option JSText.Units)) (k : JSText.Units → Term Value) :
    (applyOptional x k).out.value =
      if x.out.value.isNone then .undef else (k (x.out.value.getD [])).out.value := by
  rw [applyOptional, Term.bind_out, Outcome.bind]
  cases x.out.value <;> rfl

@[simp] theorem applyOptional_ok (x : Term (Option JSText.Units)) (k : JSText.Units → Term Value) :
    (applyOptional x k).out.ok =
      (x.out.ok && (if x.out.value.isNone then true else (k (x.out.value.getD [])).out.ok)) := by
  rw [applyOptional, Term.bind_out, Outcome.bind]
  cases x.out.value <;> rfl

@[simp] theorem applyOptional_fault (x : Term (Option JSText.Units)) (k : JSText.Units → Term Value) :
    (applyOptional x k).out.fault =
      if x.out.ok then
        if x.out.value.isNone then (Outcome.ret Value.undef).fault
        else (k (x.out.value.getD [])).out.fault
      else x.out.fault := by
  rw [applyOptional, Term.bind_out, Outcome.bind]
  cases x.out.value <;> cases x.out.ok <;> rfl

end Source.Scalar

@[simp] theorem JSNumber.same_empty_length : (ord 0).same (fromBig 0) = true := by decide +kernel
@[simp] theorem JSNumber.valid_positive_zero : (ord 0).Valid := by decide +kernel
