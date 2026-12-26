import EcmaArrayMethodsRead

namespace ECMA.Arrays.Methods

/- Track the integer multiplier of the accumulator in a callback. A
   decision is made only when the multiplier is constant and the guards
   are independent of the accumulator. The remainder can still depend
   nonlinearly on the input and capture. -/
open AsyncFunctions (Arithmetic Condition)
namespace Gain

def literal : Arithmetic → Option Int
  | .big n => some n
  | .neg (.big n) => some (-n)
  | _ => none

def product (a b : Arithmetic) (l r : Int) :=
  if l = 0 ∧ r = 0 then some 0
  else match literal a with
    | some k => some (k*r)
    | none => (literal b).map (l * ·)

def coefficient (name : Ident) : Arithmetic → Option Int
  | .var key => some (if key = name then 1 else 0)
  | .big _ => some 0
  | .neg a => (coefficient name a).map (- ·)
  | .add a b => do return (← coefficient name a) + (← coefficient name b)
  | .sub a b => do return (← coefficient name a) - (← coefficient name b)
  | .mul a b => do product a b (← coefficient name a) (← coefficient name b)

def independent (name : Ident) : Condition → Bool
  | .bool _ => true
  | .compare _ a b => coefficient name a == some 0 && coefficient name b == some 0
  | .not p => independent name p
  | .and l r | .or l r => independent name l && independent name r
  | .branch p l r => independent name p && independent name l && independent name r

def multiplier (name : Ident) : Expression → Option Int
  | .arithmetic a => coefficient name a
  | .branch p l r => do
    _root_.guard (independent name p)
    let k ← multiplier name l
    _root_.guard (k = (← multiplier name r))
    return k

def Shift (s t : Effect.Store) (name : Ident) (delta : Int) :=
  ∀ key, s key = t key + (if key = name then 1 else 0) * delta

variable {name : Ident} {s t : Effect.Store} {k l r delta : Int} {a b : Arithmetic}

theorem literal_value (eq : literal a = some k) (s : Effect.Store) : a.eval s = k := by
  cases a with
  | neg inner => cases inner <;> cases eq <;> rfl
  | _ => cases eq <;> rfl

theorem product_shift (ok : product a b l r = some k)
    (left : a.eval s = a.eval t + l*delta) (right : b.eval s = b.eval t + r*delta) :
    a.eval s * b.eval s = a.eval t * b.eval t + k * delta := by
  rw [product] at ok
  split at ok
  next zero =>
    cases ok
    rw [left,right,zero.1,zero.2]
    simp
  next =>
    split at ok
    next n ha =>
      cases ok
      rw [literal_value ha s,literal_value ha t,right]
      grind
    next =>
      obtain ⟨n,hb,rfl⟩ := Option.map_eq_some_iff.mp ok
      rw [literal_value hb s,literal_value hb t,left]
      grind

theorem coefficient_shift (shift : Shift s t name delta) (expr : Arithmetic)
    (ok : coefficient name expr = some k) : expr.eval s = expr.eval t + k*delta := by
  induction expr generalizing k with
  | var key => cases ok; exact shift key
  | big n => cases ok; simp [Arithmetic.eval]
  | neg a ih =>
    obtain ⟨v,h,rfl⟩ := Option.map_eq_some_iff.mp ok
    rw [Arithmetic.eval,Arithmetic.eval,ih h,Int.neg_mul]
    omega
  | add a b left right | sub a b left right =>
    obtain ⟨u,hu,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨v,hv,ret⟩ := Option.bind_eq_some_iff.mp rest
    cases ret
    rw [Arithmetic.eval,Arithmetic.eval,left hu,right hv]
    grind
  | mul a b left right =>
    obtain ⟨u,hu,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨v,hv,ret⟩ := Option.bind_eq_some_iff.mp rest
    exact product_shift ret (left hu) (right hv)

theorem independent_shift (shift : Shift s t name delta) (p : Condition)
    (ok : independent name p = true) : p.eval s = p.eval t := by
  induction p with
  | bool => rfl
  | compare op a b =>
    rw [independent,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at ok
    rw [Condition.eval,Condition.eval,coefficient_shift shift a ok.1,coefficient_shift shift b ok.2]
    simp
  | not p ih => rw [Condition.eval,Condition.eval,ih ok]
  | and l r left right | or l r left right =>
    rw [independent,Bool.and_eq_true] at ok
    rw [Condition.eval,Condition.eval,left ok.1,right ok.2]
  | branch p l r cond left right =>
    rw [independent,Bool.and_eq_true,Bool.and_eq_true] at ok
    rw [Condition.eval,Condition.eval,cond ok.1.1,left ok.1.2,right ok.2]

theorem multiplier_shift (shift : Shift s t name delta) (expr : Expression)
    (ok : multiplier name expr = some k) : expr.eval s = expr.eval t + k*delta := by
  induction expr generalizing k with
  | arithmetic a => exact coefficient_shift shift a ok
  | branch p l r left right =>
    rw [multiplier] at ok
    obtain ⟨_,condition,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨u,hu,afterLeft⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨v,hv,afterRight⟩ := Option.bind_eq_some_iff.mp afterLeft
    obtain ⟨_,eq,ret⟩ := Option.bind_eq_some_iff.mp afterRight
    simp [_root_.guard] at condition eq
    cases ret
    subst v
    rw [Expression.eval,Expression.eval,independent_shift shift p condition]
    split
    · exact left hu
    · exact right hv

end Gain

end ECMA.Arrays.Methods
