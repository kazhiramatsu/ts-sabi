import RegExpIndexSearch
import RegExpStream
import EcmaOperators

namespace ECMA.RegExp.Index
open JSText

/- RegExpBuiltinExec and RegExp.prototype.test for intrinsic instances on
   string arguments. lastIndex is an own numeric data property, possibly
   non-writable. No object coercions, custom exec, result captures or legacy
   RegExp statics are modeled. Signed zero, NaN, fractional numbers and
   infinities are handled by the numeric part of ToLength. -/
structure Matcher where
  plan : Plan
  unicode : Bool
  multiline : Bool
  global : Bool
  sticky : Bool
  deriving DecidableEq, Repr

def Matcher.stateful (r : Matcher) : Bool := r.global || r.sticky

def toLength (n : JSNumber) : Nat :=
  if n.isNaN || n.negative then 0
  else if n.isFinite then min n.asInt.toNat (limit - 1)
  else limit - 1

structure Cell where
  lastIndex : JSNumber
  writable : Bool := true
  deriving DecidableEq

structure Reply where
  result : Except Error Bool
  cell : Cell

def Matcher.probe (r : Matcher) (xs : Units) (index : Nat) : Option Found :=
  (locate r.multiline index outside (decode r.unicode xs)).bind (r.plan.scan r.multiline r.sticky)

def Matcher.offset (r : Matcher) (cell : Cell) : Nat :=
  if r.stateful then toLength cell.lastIndex else 0

def Matcher.hit (r : Matcher) (xs : Units) (cell : Cell) : Option Found :=
  r.probe xs (r.offset cell)

def Matcher.updatedIndex (r : Matcher) (xs : Units) (cell : Cell) : Nat :=
  match r.hit xs cell with
  | none => 0
  | some found => xs.length - units found.last.tail

def Matcher.test (r : Matcher) (xs : Units) (cell : Cell) : Reply :=
  let hit := r.hit xs cell
  if r.stateful then
    if cell.writable then
      let next : Nat := match hit with
        | none => 0
        | some found => xs.length - units found.last.tail
      ⟨.ok hit.isSome, ⟨.fromBig next,true⟩⟩
    else ⟨.error .typeError, cell⟩
  else ⟨.ok hit.isSome, cell⟩

theorem Matcher.probe_iff (r : Matcher) (xs : Units) (index : Nat) :
    (r.probe xs index).isSome = true ↔
      ∃ s, locate r.multiline index outside (decode r.unicode xs) = some s ∧
        ∃ mid ∈ schedule r.multiline r.sticky s, ∃ last,
          Matches r.multiline r.plan.erase mid last := by
  simp only [probe, ← Plan.scan_iff, Option.isSome_iff_exists, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨hit,s,h,found⟩
    exact ⟨s,h,hit,found⟩
  · rintro ⟨s,h,hit,found⟩
    exact ⟨hit,s,h,found⟩

theorem Matcher.past_end (r : Matcher) (xs : Units) (index : Nat) (beyond : xs.length < index) :
    r.probe xs index = none := by
  have past := (locate_none r.multiline index outside (decode r.unicode xs)).mpr
    (by rw [decode_width]; exact beyond)
  simp [probe, past]

theorem Matcher.updated_bound (r : Matcher) (xs : Units) (cell : Cell) :
    r.updatedIndex xs cell ≤ xs.length := by
  unfold updatedIndex
  split
  · exact Nat.zero_le _
  · exact Nat.sub_le ..

theorem Matcher.writable (r : Matcher) (xs : Units) (cell : Cell)
    (active : r.stateful = true) (allowed : cell.writable = true) :
    r.test xs cell = ⟨.ok (r.hit xs cell).isSome, ⟨.fromBig (r.updatedIndex xs cell),true⟩⟩ := by
  unfold test updatedIndex
  simp only [active, allowed, ite_true]

theorem Matcher.locked (r : Matcher) (xs : Units) (cell : Cell)
    (active : r.stateful = true) (frozen : cell.writable = false) :
    r.test xs cell = ⟨.error .typeError,cell⟩ := by simp [test, active, frozen]

theorem Matcher.unchanged (r : Matcher) (xs : Units) (cell : Cell)
    (plain : r.stateful = false) :
    r.test xs cell = ⟨.ok (r.hit xs cell).isSome,cell⟩ := by simp [test, plain]

theorem Matcher.reset (r : Matcher) (xs : Units) (cell : Cell)
    (active : r.stateful = true) (allowed : cell.writable = true)
    (miss : r.hit xs cell = none) :
    r.test xs cell = ⟨.ok false, ⟨.ord 0,true⟩⟩ := by
  rw [r.writable xs cell active allowed, updatedIndex, miss]
  have zero : JSNumber.fromBig 0 = .ord 0 := by decide +kernel
  change (⟨.ok false, ⟨.fromBig 0,true⟩⟩ : Reply) = _
  rw [zero]

theorem Matcher.written_exact (r : Matcher) (xs : Units) (cell : Cell)
    (active : r.stateful = true) (allowed : cell.writable = true) (legal : Valid xs) :
    (r.test xs cell).cell.lastIndex.toBig? = some (r.updatedIndex xs cell : Int) := by
  rw [r.writable xs cell active allowed]
  exact JSNumber.length_conversion _ (Nat.lt_of_le_of_lt (r.updated_bound xs cell) legal)

theorem Matcher.unshifted (r : Matcher) (xs : Units) (cell : Cell)
    (initial : r.offset cell = 0) (free : r.sticky = false) :
    (r.hit xs cell).isSome = r.plan.erase.testWith r.unicode r.multiline xs := by
  apply Bool.eq_iff_iff.mpr
  rw [Pattern.testWith_iff, hit, initial, probe, locate_start, Option.bind_some, free,
    Plan.scan_hit]


theorem toLength_number (x : JSNumber) (n : Nat) (legal : n < limit)
    (nonneg : (x.isNaN || x.negative) = false)
    (integer : x.isInteger = true) (value : x.asInt = n) : toLength x = n := by
  have finite : x.isFinite = true := by
    unfold JSNumber.isInteger at integer
    unfold JSNumber.isFinite
    cases eq : x.raw with
    | nan => rw [eq] at integer; contradiction
    | ord r => rw [eq] at integer; exact decide_eq_true (of_decide_eq_true integer).1
  rw [toLength, nonneg, finite, value]
  simp
  unfold limit at legal
  omega

theorem nonnegative_signed (n m : Nat) :
    let x := JSNumber.ord (JSNum.signed (decide ((n : Int) < 0)) m)
    (x.isNaN || x.negative) = false := by
  simp [JSNum.signed, show ¬(n : Int) < 0 by omega]

theorem toLength_exact (n : Nat) (legal : n < limit) : toLength (.fromBig n) = n := by
  have small : (n : Int).natAbs ≤ 2^53 := Nat.le_of_lt legal
  apply toLength_number _ _ legal _ (JSNumber.integer_fromBig _ small)
    (JSNumber.asInt_fromBig _ small)
  unfold JSNumber.fromBig
  exact nonnegative_signed n _

theorem Matcher.next_offset (r : Matcher) (xs : Units) (cell : Cell)
    (active : r.stateful = true) (allowed : cell.writable = true) (legal : Valid xs) :
    r.offset (r.test xs cell).cell = r.updatedIndex xs cell := by
  rw [r.writable xs cell active allowed, offset, ite_eq_left active]
  exact toLength_exact _ (Nat.lt_of_le_of_lt (r.updated_bound xs cell) legal)

theorem Matcher.span (r : Matcher) (xs : Units) (cell : Cell) (found : Found)
    (hit : r.hit xs cell = some found) :
    ∃ head skipped consumed,
      decode r.unicode xs = head ++ skipped ++ consumed ++ found.last.tail ∧
      found.first.tail = consumed ++ found.last.tail ∧
      (r.sticky = true → skipped = []) ∧
      units head ≤ r.offset cell ∧
      containsOffset (r.offset cell - units head) (skipped ++ found.first.tail) ∧
      r.updatedIndex xs cell = units head + units skipped + units consumed := by
  obtain ⟨s, start, scan⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨head, full, _, le, pos⟩ := located _ _ _ _ _ start
  obtain ⟨first, run⟩ := Plan.scan_sound scan
  obtain ⟨consumed, matched, _⟩ := Run.suffix run
  have skip : ∃ skipped, s.tail = skipped ++ found.first.tail ∧ (r.sticky = true → skipped = []) := by
    rw [schedule] at first
    split at first
    · obtain eq := List.mem_singleton.mp first
      exact ⟨[], by rw [eq]; rfl, fun _ => rfl⟩
    · rename_i free
      obtain ⟨skipped, eq, _⟩ := (positions_iff ..).mp first
      exact ⟨skipped, eq, fun active => False.elim (free active)⟩
  obtain ⟨skipped, suffix, sticky⟩ := skip
  refine ⟨head,skipped,consumed, ?_, matched, sticky, le, ?_, ?_⟩
  · simp only [full, suffix, matched, List.append_assoc]
  · rwa [← suffix]
  · have total := decode_width r.unicode xs
    rw [full, suffix, matched, units_append, units_append, units_append] at total
    rw [updatedIndex, hit]
    simp only
    omega

end ECMA.RegExp.Index
