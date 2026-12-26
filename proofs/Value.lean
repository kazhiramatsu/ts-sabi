import Predicate
import Signed
import Outcome

namespace Primitive

/- A primitive value carries its payload. The older finite model is the
   quotient observable by typeof guards. -/
inductive Value where
  | str (units : List UInt16)
  | num (number : JSNumber)
  | big (integer : Int)
  | bool (bit : Bool)
  | sym (identity : Nat)
  | null
  | undef
  deriving Inhabited

@[simp] def Value.tag : Value → Atom
  | .str _ => .str
  | .num _ => .num
  | .big _ => .big
  | .bool _ => .bool
  | .sym _ => .sym
  | .null => .null
  | .undef => .undef

def representative : Atom → Value
  | .str => .str []
  | .num => .num (.ord 0)
  | .big => .big 0
  | .bool => .bool false
  | .sym => .sym 0
  | .null => .null
  | .undef => .undef

theorem tag_onto (a : Atom) : (representative a).tag = a := by
  cases a <;> rfl

def ValidGuard (p : Predicate) : Prop :=
  ∀ v : Value, accepts p.domain v.tag →
    (eval v.tag p.body = true ↔ accepts p.target v.tag)

theorem valid_iff (p : Predicate) : ValidGuard p ↔ Correct p := by
  constructor
  · intro h a
    simpa only [tag_onto] using h (representative a)
  · exact fun h v => h v.tag

@[simp] def callGuard (p : Predicate) (v : Value) : Outcome Bool :=
  Outcome.ret (eval v.tag p.body)

theorem guard_branch (p : Predicate) (h : Correct p) (v : Value)
    (hv : accepts p.domain v.tag) (b : Bool) :
    (callGuard p v).run = some b ↔
      (if b then accepts p.target v.tag else ¬ accepts p.target v.tag) := by
  rw [callGuard, Outcome.run_ret, Option.some.injEq, ← h _ hv]
  cases b <;> cases eval v.tag p.body <;> simp

@[simp] def Value.asText : Value → Outcome (List UInt16)
  | .str x => Outcome.ret x
  | _ => ⟨[], false, .projection⟩
@[simp] def Value.asBig : Value → Outcome Int
  | .big x => Outcome.ret x
  | _ => ⟨0, false, .projection⟩
@[simp] def Value.asBool : Value → Outcome Bool
  | .bool x => Outcome.ret x
  | _ => ⟨false, false, .projection⟩
@[simp] def Value.asNumber : Value → Outcome JSNumber
  | .num x => Outcome.ret x
  | _ => ⟨.nan, false, .projection⟩

theorem text_success (v : Value) (x : List UInt16) :
    v.asText.run = some x ↔ v = .str x := by cases v <;> simp [Outcome.run]
theorem big_success (v : Value) (x : Int) :
    v.asBig.run = some x ↔ v = .big x := by cases v <;> simp [Outcome.run]
theorem bool_success (v : Value) (x : Bool) :
    v.asBool.run = some x ↔ v = .bool x := by cases v <;> simp [Outcome.run]
theorem num_success (v : Value) (x : JSNumber) :
    v.asNumber.run = some x ↔ v = .num x := by cases v <;> simp [Outcome.run]

end Primitive

namespace Primitive

@[simp] def Value.same : Value → Value → Bool
  | .str a, .str b => a == b
  | .num a, .num b => JSNumber.eq a b
  | .big a, .big b => a == b
  | .bool a, .bool b => a == b
  | .sym a, .sym b => a == b
  | .null, .null | .undef, .undef => true
  | _, _ => false

theorem same_tag {x y : Value} (h : x.same y = true) : x.tag = y.tag := by
  cases x <;> cases y <;> simp_all

def unsignedZero : JSNumber → JSNumber
  | .negZero => .ord 0
  | n => n

def collapseZero : Value → Value
  | .num n => .num (unsignedZero n)
  | v => v

theorem same_iff (x y : Value) :
    x.same y = true ↔ collapseZero x = collapseZero y ∧ x ≠ .num .nan := by
  cases x <;> cases y <;> simp [collapseZero]
  rename_i a b
  cases a <;> cases b <;> simp [unsignedZero]

end Primitive
