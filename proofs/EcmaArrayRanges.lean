import EcmaArraySpliceValidity

/- ECMA-262 (2025) §§23.1.3.4, 7, 26 and 33. Numeric parameters are
   primitive Numbers. An omitted or explicitly undefined end is none.
   Each method has a standard prototype, numeric data properties and
   no indexed prototype properties, accessors, proxies or reentrancy.
   Only toReversed returns a new array. Its holes become own undefined
   values. The other three methods return their receiver on success. -/
namespace ECMA.Arrays.Sparse.RangeOps
open Primitive Splice

inductive Method where
  | reverse
  | toReversed
  | copyWithin (target start : JSNumber) (stop : Option JSNumber)
  | fill (value : Value) (start : JSNumber) (stop : Option JSNumber)

def Method.fresh : Method → Bool
  | .toReversed => true
  | _ => false

def endIndex (length : Nat) : Option JSNumber → Nat
  | none => length
  | some n => startIndex length n

structure Interval where
  source : Nat
  target : Nat
  count : Nat

def interval (length : Nat) (target start : JSNumber) (stop : Option JSNumber) : Interval :=
  let src := startIndex length start
  let dest := startIndex length target
  ⟨src,dest,min (endIndex length stop - src) (length - dest)⟩

def runCopy (s : State) (r : Interval) :=
  if r.source < r.target && r.target < r.source + r.count then
    right s r.source r.target r.count
  else left s r.source r.target r.count

def writeRun (s : State) (v : Value) (start : Nat) : Nat → Completion
  | 0 => done s
  | n+1 => (s.write (.nat start) v).bind fun t => writeRun t v (start+1) n

def runFill (s : State) (v : Value) (start : JSNumber) (stop : Option JSNumber) :=
  let i := startIndex s.length start
  writeRun s v i (endIndex s.length stop - i)

def putSlot (s : State) (i : Nat) : Option Value → Completion
  | some v => s.write (.nat i) v
  | none => s.erase (.nat i)

def swap (s : State) (low high : Nat) : Completion :=
  let a := present s low
  let b := present s high
  if a.isNone && b.isNone then done s
  else (putSlot s low b).bind fun t => putSlot t high a

def swaps (s : State) (start stop : Nat) : Nat → Completion
  | 0 => done s
  | n+1 => (swap s start (stop-1)).bind fun t => swaps t (start+1) (stop-1) n

def reversed (s : State) : State :=
  Splice.fresh s.length fun i => some (s.get (.nat (s.length - 1 - i)))

def Method.run (s : State) : Method → Completion
  | .reverse => swaps s 0 s.length (s.length/2)
  | .toReversed => done (reversed s)
  | .copyWithin target start stop => runCopy s (interval s.length target start stop)
  | .fill v start stop => runFill s v start stop

theorem end_bound (length : Nat) (stop : Option JSNumber) : endIndex length stop ≤ length := by
  cases stop
  · exact Nat.le_refl _
  · exact start_bound _ _

def Interval.fits (r : Interval) (length : Nat) :=
  r.source + r.count ≤ length ∧ r.target + r.count ≤ length

theorem interval_fits (length : Nat) (target start : JSNumber) (stop : Option JSNumber) :
    (interval length target start stop).fits length := by
  have s := start_bound length start
  have d := start_bound length target
  have e := end_bound length stop
  simp only [Interval.fits, interval]
  omega

theorem count_bound (length : Nat) (start : JSNumber) (stop : Option JSNumber) :
    startIndex length start + (endIndex length stop - startIndex length start) ≤ length := by
  have s := start_bound length start
  have e := end_bound length stop
  omega

end ECMA.Arrays.Sparse.RangeOps
