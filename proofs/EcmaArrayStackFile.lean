import EcmaArrayStackDense
import EcmaArrayIndexedExpr

/- Replace a copied array's last element or create the first one. The
   popped value can feed pure bigint arithmetic after a nullish default.
   A discarded pop is modeled by a dead binding. Its value does not
   occur in the checked expression. The specification may bind the last
   value independently with xs.at(-1) and its own default. -/
namespace ECMA.Arrays.Sparse.Stack
open Primitive

structure File where
  name : Ident
  array : Ident
  capture : Option Ident
  target : Ident
  old : Option Ident
  fallback : Int
  formula : Indexed.Formula
  postArray : Ident
  postCapture : Option Ident
  result : Ident
  postOld : Option Ident
  specFallback : Int
  item : Ident
  index : Ident
  spec : Indexed.Formula
  deriving DecidableEq

def rebuild (xs : List Int) (v : Int) := xs.dropLast ++ [v]

def File.value (f : File) (c x : Int) := f.formula.value c 0 x

def File.expected (f : File) (c x : Int) := f.spec.value c 0 x

def File.newLast (f : File) (xs : List Int) (c : Int) := f.value c (xs.getLast?.getD f.fallback)

def File.specLast (f : File) (xs : List Int) (c : Int) := f.expected c (xs.getLast?.getD f.specFallback)

def File.typed (f : File) (xs : List Int) (c : Int) : Term (List Int) :=
  Term.unary (f.formula.typed c (.ord 0) (Term.ret (xs.getLast?.getD f.fallback))) (rebuild xs)

def bigint (e : Expr) : Option Int :=
  match Indexed.runCode e with
  | some (.ok (.big v)) => some v
  | _ => none

def coalesce (v : Value) (fallback : Int) : Option Int :=
  bigint (.bin .coalesce (.lit v) (.lit (.big fallback)))

def computed (formula : Indexed.Formula) (c x : Int) :=
  bigint (formula.code c (.ord 0) (.big x))

def File.execute (f : File) (xs : List Int) (c : Int) : Option State := do
  let out := pop (copy xs)
  let old ← coalesce (← out.result.toOption) f.fallback
  let v ← computed f.formula c old
  let next := push out.state [.big v]
  let _ ← next.result.toOption
  return next.state

def File.output (f : File) (xs : List Int) (c : Int) := (f.execute xs c).bind Dense.values

def minusOne : JSNumber := .ord (-0x3ff0000000000000)

def lastValue (xs : List Int) := run (xs.map Value.big) (.atIndex minusOne)

variable {xs : List Int}

theorem zero_exact : (JSNumber.ord 0).toBig? = some (Int.ofNat 0) := by decide +kernel

theorem coalesced (x : Option Int) (fallback : Int) :
    coalesce (box x) fallback = some (x.getD fallback) := by cases x <;> rfl

theorem computes (formula : Indexed.Formula) (c x : Int) :
    computed formula c x = some (formula.value c 0 x) := by
  rw [computed, bigint, formula.runtime c x zero_exact]

theorem last_read (valid : xs.length < NativeArray.limit) : lastValue xs = box xs.getLast? := by
  have negative : minusOne.offset = .integer (-1) := by decide +kernel
  have ok : (xs.map Value.big).length < NativeArray.limit := by simpa using valid
  rw [lastValue, run, relative_eq _ ok, negative, List.getLast?_eq_getElem?]
  cases xs with
  | nil => rfl
  | cons x rest =>
    have rel : Offset.relative (rest.length+1) (-1) = rest.length := by
      unfold Offset.relative
      split <;> omega
    simp only [Offset.at?, List.length_map, List.length_cons, rel, Nat.add_sub_cancel,
      List.getElem?_map, Int.natCast_nonneg, ite_true, Int.toNat_natCast]
    cases (x :: rest)[rest.length]? <;> rfl

theorem rebuilt_length (xs : List Int) (x : Int) : (rebuild xs x).length = xs.length - 1 + 1 := by
  simp [rebuild]

theorem rebuilt_valid (valid : xs.length < NativeArray.limit) (x : Int) :
    (rebuild xs x).length < NativeArray.limit := by
  rw [rebuilt_length]
  unfold NativeArray.limit at *
  omega

theorem File.typed_executes (f : File) (c : Int) (xs : List Int) :
    (f.typed xs c).execute = .ok (rebuild xs (f.newLast xs c)) := by
  rw [typed, Term.execute_unary, f.formula.typed_value c zero_exact (Term.execute_ret _)]
  rfl

theorem File.executes (f : File) (c : Int) (valid : xs.length < NativeArray.limit) :
    f.execute xs c = some (copy (rebuild xs (f.newLast xs c))) := by
  let x := f.newLast xs c
  have room : xs.dropLast.length + [x].length ≤ maxLength := by
    rw [List.length_dropLast, List.length_singleton]
    unfold NativeArray.limit at valid
    unfold maxLength
    omega
  have pushed := push_copy room
  change push (copy xs.dropLast) [.big (f.formula.value c 0 (xs.getLast?.getD f.fallback))] = _
    at pushed
  simp only [execute, pop_copy valid, Except.toOption, bind, Option.bind, coalesced, computes, pushed]
  rfl

theorem File.returns (f : File) (c : Int) (valid : xs.length < NativeArray.limit) :
    f.output xs c = some (rebuild xs (f.newLast xs c)) := by
  rw [output, f.executes c valid, Option.bind_some, Dense.values_copy]

end ECMA.Arrays.Sparse.Stack
