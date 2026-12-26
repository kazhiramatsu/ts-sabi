import EcmaArraySparseProgram
import EcmaArraySearch

/- Array iteration with updates to the receiver during a callback.
   The initial length fixes the range. HasProperty and Get observe the
   receiver at each visit. No indexed prototype properties, getters,
   proxies, non-default species or observable result aliases are allowed.
   The callback can close over thisArg and arbitrary extra mutable state.
   The source array argument denotes the single mutable receiver. -/
namespace ECMA.Arrays.Sparse.Iteration
open Primitive
open Methods (Reply Trace indices)

inductive Method where
  | forEach
  | map
  | filter
  | every
  | someIn
  | find (last : Bool)
  | findIndex (last : Bool)
  deriving DecidableEq

def Method.last : Method → Bool
  | .find last | .findIndex last => last
  | _ => false

def Method.skipHoles : Method → Bool
  | .find _ | .findIndex _ => false
  | _ => true

structure Receiver (σ : Type) where
  array : State
  context : σ

abbrev Callback (σ : Type) := Receiver σ → Value → JSNumber → Reply (Receiver σ) Error Value

-- Only a normal exit can reveal a fresh output array.
inductive Result where
  | scalar (v : Value)
  | array (state : State)

inductive Progress where
  | more (target : State)
  | stop (answer : Value)

def blank (n : Nat) : State := { length := n, slots := fun _ => none }

def Method.start (length : Nat) : Method → State
  | .map => blank length
  | _ => blank 0

def Method.accept (target : State) (i : Nat) (item answer : Value) : Method → Progress
  | .forEach => .more target
  | .map => .more (target.put (.nat i) { value := answer })
  | .filter =>
    if truthy answer then .more (target.put (.nat target.length) { value := item })
    else .more target
  | .every => if truthy answer then .more target else .stop (.bool false)
  | .someIn => if truthy answer then .stop (.bool true) else .more target
  | .find _ => if truthy answer then .stop item else .more target
  | .findIndex _ => if truthy answer then .stop (.num (.fromBig i)) else .more target

def Method.finish (method : Method) : Progress → Result
  | .stop x => .scalar x
  | .more target =>
    match method with
    | .forEach | .find _ => .scalar .undef
    | .map | .filter => .array target
    | .someIn => .scalar (.bool false)
    | .every => .scalar (.bool true)
    | .findIndex _ => .scalar (.num (Locate.indexNumber none))

variable {σ : Type}

abbrev Segment (σ : Type) := Trace (Receiver σ) Error Progress

def walk (method : Method) (cb : Callback σ) (s : Receiver σ) (target : State) :
    List Nat → Segment σ
  | [] => ⟨⟨s, .ok (.more target)⟩, []⟩
  | i :: rest =>
    if method.skipHoles && !s.array.has (.nat i) then walk method cb s target rest
    else
      let item := s.array.get (.nat i)
      match cb s item (.fromBig i) with
      | ⟨t, .error e⟩ => ⟨⟨t, .error e⟩, [i]⟩
      | ⟨t, .ok answer⟩ =>
        match method.accept target i item answer with
        | .stop v => ⟨⟨t, .ok (.stop v)⟩, [i]⟩
        | .more next => (walk method cb t next rest).record i

def traverse (method : Method) (cb : Callback σ) (s : Receiver σ) : Segment σ :=
  let n := s.array.length
  walk method cb s (method.start n) (indices method.last n)

def run (method : Method) (cb : Callback σ) (s : Receiver σ) : Trace (Receiver σ) Error Result :=
  (traverse method cb s).map method.finish

-- These indexed rules specify exactly when a callback can be omitted.
-- An abrupt result or a decisive predicate has no continuation.
inductive Visits (m : Method) (cb : Callback σ) :
    Receiver σ → State → List Nat → Segment σ → Prop
  | finished {s target} : Visits m cb s target [] ⟨⟨s, .ok (.more target)⟩, []⟩
  | skip {s : Receiver σ} {target i rest out}
      (absent : (m.skipHoles && !s.array.has (.nat i)) = true)
      (later : Visits m cb s target rest out) : Visits m cb s target (i :: rest) out
  | abrupt {s : Receiver σ} {t target i rest e}
      (visit : (m.skipHoles && !s.array.has (.nat i)) = false)
      (thrown : cb s (s.array.get (.nat i)) (.fromBig i) = ⟨t, .error e⟩) :
      Visits m cb s target (i :: rest) ⟨⟨t, .error e⟩, [i]⟩
  | stop {s : Receiver σ} {t target i rest v answer}
      (visit : (m.skipHoles && !s.array.has (.nat i)) = false)
      (ok : cb s (s.array.get (.nat i)) (.fromBig i) = ⟨t, .ok v⟩)
      (halt : m.accept target i (s.array.get (.nat i)) v = .stop answer) :
      Visits m cb s target (i :: rest) ⟨⟨t, .ok (.stop answer)⟩, [i]⟩
  | more {s : Receiver σ} {t target i rest v next out}
      (visit : (m.skipHoles && !s.array.has (.nat i)) = false)
      (ok : cb s (s.array.get (.nat i)) (.fromBig i) = ⟨t, .ok v⟩)
      (again : m.accept target i (s.array.get (.nat i)) v = .more next)
      (later : Visits m cb t next rest out) :
      Visits m cb s target (i :: rest) (out.record i)

variable {m : Method} {cb : Callback σ} {s : Receiver σ} {target : State} {plan : List Nat}
  {out : Segment σ}

theorem Visits.result (proof : Visits m cb s target plan out) : walk m cb s target plan = out := by
  induction proof with
  | finished => rfl
  | skip absent _ ih => simp only [walk, absent, ite_true, ih]
  | abrupt visit thrown => simp only [walk, visit, Bool.false_eq_true, ite_false, thrown]
  | stop visit ok halt => simp only [walk, visit, Bool.false_eq_true, ite_false, ok, halt]
  | more visit ok again _ ih => simp only [walk, visit, Bool.false_eq_true, ite_false, ok, again, ih]

theorem visits_walk (m : Method) (cb : Callback σ) (s : Receiver σ) (target : State)
    (plan : List Nat) : Visits m cb s target plan (walk m cb s target plan) := by
  induction plan generalizing s target with
  | nil => exact .finished
  | cons i rest ih =>
    rw [walk]
    cases skip : m.skipHoles && !s.array.has (.nat i) with
    | true => exact .skip skip (ih ..)
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      cases reply : cb s (s.array.get (.nat i)) (.fromBig i) with
      | mk t answer =>
        cases answer with
        | error e => exact .abrupt skip reply
        | ok value =>
          simp only
          cases next : m.accept target i (s.array.get (.nat i)) value with
          | stop a => exact .stop skip reply next
          | more a => exact .more skip reply next (ih ..)

theorem visits_iff : Visits m cb s target plan out ↔ walk m cb s target plan = out := by
  constructor
  · exact Visits.result
  · rintro rfl
    exact visits_walk ..

end ECMA.Arrays.Sparse.Iteration
