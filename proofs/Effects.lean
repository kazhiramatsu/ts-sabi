import Execution

/- First-fault behavior for the operations that can fail a verification
   obligation, including checks that are stricter than runtime exceptions. -/
namespace Outcome
variable {α : Type}

def checked (fault : Fault) : Option α → Except Fault α
  | some x => .ok x
  | none => .error fault

theorem observe_checked (x : Outcome α) :
    x.observe = checked x.fault x.run := by
  cases h : x.ok <;> simp [observe, run, h, checked]

theorem observe_ret (v : α) : (ret v).observe = .ok v := rfl

theorem observe_index [Inhabited α] (xs : List α) (i : Nat) :
    (atIndex (ret xs) i).observe = checked .bounds xs[i]? := by
  rw [observe_checked, run_index, run_ret]
  rfl

theorem observe_end [Inhabited α] (xs : List α) (k : Nat) :
    (fromEnd (ret xs) k).observe =
    checked .bounds (if k ≤ xs.length then xs[xs.length - k]? else none) := by
  rw [observe_checked, run_from_end, run_ret]
  rfl

theorem observe_lookup [Inhabited α] (xs : List α) (key : JSNumber) :
    (lookup xs key).observe = checked .bounds (key.index?.bind (fun i => xs[i]?)) := by
  rw [observe_checked, run_lookup]
  rfl

end Outcome

namespace Term
variable {α β : Type}

theorem execute_ret (v : α) : (ret v).execute = .ok v := rfl

theorem execute_fail [Inhabited α] (f : Fault) : (fail (α := α) f).execute = .error f := rfl

theorem execute_unary (x : Term α) (op : α → β) :
    (unary x op).execute = x.execute.map op := Outcome.observe_unary _ _

theorem execute_divisor (x y : Term Int) (op : Int → Int → Int) :
    (withDivisor x y op).execute =
      x.execute.bind (fun a => y.execute.bind (fun b =>
        if b = 0 then .error .divisor else .ok (op a b))) := by
  simp only [execute, withDivisor, Outcome.withDivisor, Outcome.observe_bind]
  congr 1
  funext a
  congr 1
  funext b
  by_cases h : b = 0 <;> simp [Outcome.observe, h]

theorem execute_toBig (x : Term JSNumber) :
    (toBig x).execute =
      x.execute.bind (fun n => Outcome.checked .conversion n.toBig?) := by
  simp only [execute, toBig, Outcome.observe_bind]
  congr 1
  funext n
  rw [Outcome.observe_checked, Outcome.run_toBig]
  rfl

theorem execute_array (x : Term (List α)) :
    (makeArray x).execute = x.execute.bind (fun xs =>
      if xs.length < NativeArray.limit then .ok xs else .error .capacity) := by
  simp only [execute, makeArray, Outcome.makeArray, Outcome.observe_bind]
  congr 1
  funext xs
  simp [Outcome.observe, NativeArray.valid]

theorem execute_atIndex [Inhabited α] (x : Term (List α)) (i : Nat) :
    (atIndex x i).execute =
      x.execute.bind (fun xs => Outcome.checked .bounds xs[i]?) := by
  simp only [execute, atIndex, Outcome.atIndex, Outcome.observe_bind]
  congr 1
  funext xs
  exact Outcome.observe_index xs i

theorem execute_fromEnd [Inhabited α] (x : Term (List α)) (k : Nat) :
    (fromEnd x k).execute = x.execute.bind (fun xs =>
      Outcome.checked .bounds (if k ≤ xs.length then xs[xs.length - k]? else none)) := by
  simp only [execute, fromEnd, Outcome.fromEnd, Outcome.observe_bind]
  congr 1
  funext xs
  exact Outcome.observe_end xs k

theorem execute_byNumber [Inhabited α] (x : Term (List α)) (i : Term JSNumber) :
    (byNumber x i).execute = x.execute.bind (fun xs =>
      i.execute.bind (fun key => Outcome.checked .bounds (key.index?.bind (fun k => xs[k]?)))) := by
  simp only [execute, byNumber, Outcome.observe_bind, Outcome.observe_lookup]

open Primitive

theorem execute_logical (andOp : Bool) (left right : Term Value) :
    (logical andOp left right).execute = left.execute.bind
      (fun v => if v.truthy = andOp then right.execute else .ok v) := by
  simp only [execute, logical, Outcome.logical, Outcome.observe_bind, Outcome.observe_branch,
    Outcome.observe_ret, Except.bind, beq_iff_eq]

theorem execute_coalesce (x y : Term Value) :
    (coalesce x y).execute = x.execute.bind (fun v => if v.nullish then y.execute else .ok v) := by
  simp only [execute, coalesce, Outcome.coalesce, Outcome.observe_bind, Outcome.observe_branch,
    Outcome.observe_ret, Except.bind]

theorem execute_restrict (allowed : List Atom) (x : Term Value) :
    (restrictValue allowed x).execute = x.execute.bind (fun v =>
      if v.tag ∈ allowed then .ok v else .error .projection) := by
  simp only [execute, restrictValue, Outcome.restrictValue, Outcome.observe_bind]
  congr 1
  funext v
  simp only [Outcome.observe, List.contains_iff_mem]

end Term
