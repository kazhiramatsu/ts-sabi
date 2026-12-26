import RegExpIndexSearch
import RegExpStream
import RegExpCase
import EcmaOperators

namespace ECMA.RegExp.Index
open JSText

/- RegExpBuiltinExec and RegExp.prototype.test for intrinsic instances on
   string arguments. lastIndex is an own numeric data property, possibly
   non-writable. No object coercions, custom exec, result captures or legacy
   RegExp statics are modeled. Signed zero, NaN, fractional numbers and
   infinities are handled by the numeric part of ToLength. -/
structure Matcher where
  plan : Ordered
  unicode : Bool
  multiline : Bool
  global : Bool
  sticky : Bool
  project : Bool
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

theorem projected_width (unicode project : Bool) (xs : Units) :
    units (decode unicode (Case.input project xs)) = xs.length := by
  rw [decode_width, Case.length_input]

def Matcher.probe (r : Matcher) (xs : Units) (index : Nat) : Option Found :=
  (locate r.multiline index outside (decode r.unicode (Case.input r.project xs))).bind
    (r.plan.scan r.multiline r.sticky (decode r.unicode (Case.input r.project xs)))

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
      ∃ s, locate r.multiline index outside (decode r.unicode (Case.input r.project xs)) = some s ∧
        ∃ mid ∈ schedule r.multiline r.sticky s, ∃ last,
          Path r.multiline (decode r.unicode (Case.input r.project xs)) r.plan.erase mid last := by
  unfold probe
  cases loc : locate r.multiline index outside (decode r.unicode (Case.input r.project xs)) with
  | none => simp
  | some s =>
      simp only [Option.bind_some,Option.some.injEq,exists_eq_left']
      exact r.plan.scan_iff _ _ _ _ (valid_located loc)

theorem Matcher.past_end (r : Matcher) (xs : Units) (index : Nat) (beyond : xs.length < index) :
    r.probe xs index = none := by
  have past := (locate_none r.multiline index outside (decode r.unicode (Case.input r.project xs))).mpr
    (by rw [projected_width]; exact beyond)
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
    (r.hit xs cell).isSome = r.plan.erase.testWith r.unicode r.multiline (Case.input r.project xs) := by
  apply Bool.eq_iff_iff.mpr
  rw [Look.testWith_iff, hit, initial, probe, locate_start, Option.bind_some, free,
    Ordered.scan_hit]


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
      decode r.unicode (Case.input r.project xs) = head ++ skipped ++ consumed ++ found.last.tail ∧
      found.first.tail = consumed ++ found.last.tail ∧
      (r.sticky = true → skipped = []) ∧
      units head ≤ r.offset cell ∧
      containsOffset (r.offset cell - units head) (skipped ++ found.first.tail) ∧
      r.updatedIndex xs cell = units head + units skipped + units consumed := by
  obtain ⟨s, start, scan⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨head, full, _, le, pos⟩ := located _ _ _ _ _ start
  obtain ⟨first, run⟩ := Ordered.scan_sound scan (valid_located start)
  obtain ⟨consumed, matched, _⟩ := Path.suffix run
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
  · have total := projected_width r.unicode r.project xs
    rw [full, suffix, matched, units_append, units_append, units_append] at total
    rw [updatedIndex, hit]
    simp only
    omega


theorem Matcher.assertion_empty {r : Matcher} {xs : Units} {cell : Cell} {found : Found}
    {positive : Bool} {p : Look} (shape : r.plan = .ahead positive p)
    (hit : r.hit xs cell = some found) : found.first = found.last := by
  obtain ⟨_,start,selected⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,path⟩ := Ordered.scan_sound selected (valid_located start)
  rw [shape, Path, Ordered.erase, Look.Matches] at path
  exact Pos.ext path.2.1 path.2.2

/- A sticky zero-width match does not advance lastIndex. In u mode it may
   move back one code unit if the starting offset was inside a pair. -/
theorem Matcher.sticky_empty {r : Matcher} {xs : Units} {cell : Cell} {found : Found}
    (sticky : r.sticky = true) (hit : r.hit xs cell = some found)
    (empty : found.first = found.last) :
    r.updatedIndex xs cell ≤ r.offset cell ∧
    r.offset cell ≤ r.updatedIndex xs cell + 1 ∧
    (r.unicode = false → r.updatedIndex xs cell = r.offset cell) := by
  obtain ⟨head,skip,taken,full,consumed,only,le,contains,eq⟩ := r.span xs cell found hit
  obtain rfl := only sticky
  rw [empty] at consumed contains
  have length := congrArg List.length consumed
  rw [List.length_append] at length
  have nil : taken = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst taken
  simp only [List.append_nil, List.nil_append, units, Nat.add_zero] at full contains eq
  refine ⟨eq ▸ le, ?_, ?_⟩
  · cases tail : found.last.tail with
    | nil =>
        rw [tail, containsOffset] at contains
        omega
    | cons u rest =>
        rw [tail, containsOffset, width] at contains
        split at contains <;> omega
  · intro plain
    cases tail : found.last.tail with
    | nil =>
        rw [tail, containsOffset] at contains
        omega
    | cons u rest =>
        rw [tail, plain, decode_plain] at full
        have member : u ∈ (Case.input r.project xs).map UInt16.toNat := by rw [full]; simp
        obtain ⟨c,_,rfl⟩ := List.mem_map.mp member
        rw [tail, containsOffset, unit_width] at contains
        omega


/- ECMA-262 (2025), §§22.2.7.2–4. In dotAll mode (?!.) can succeed
   only after the last character. A Unicode search from zero cannot stop
   between the high and low surrogates of a code point. -/
def endAssertion : Ordered := .ahead false (.regular (.atom .any))

theorem endAssertion_attempt (m : Bool) (full : Codes) (s : Pos) (ok : s.Valid m full) :
    endAssertion.attempt m full s = if s.tail.isEmpty then some ⟨s,s⟩ else none := by
  have hasNext : probe (.regular (.atom .any)) m full s = !s.tail.isEmpty := by
    rw [Bool.eq_iff_iff, probe_iff _ _ _ _ ok]
    cases s with
    | mk a tail =>
        cases tail with
        | nil =>
            constructor
            · rintro ⟨b,t,h⟩
              cases h
            · simp
        | cons u tail => exact ⟨fun _ => rfl, fun _ => ⟨_,_,Run.atom rfl⟩⟩
  unfold Ordered.attempt endAssertion
  rw [Ordered.ends, hasNext]
  cases s.tail.isEmpty <;> rfl

theorem endAssertion_scan (m : Bool) (full : Codes) (a : Context) (cs : Codes)
    (ok : Pos.Valid m full ⟨a,cs⟩) :
    endAssertion.scan m false full ⟨a,cs⟩ =
      some ⟨⟨cursor m a cs,[]⟩, ⟨cursor m a cs,[]⟩⟩ := by
  change (positions m a cs).findSome? (endAssertion.attempt m full) = _
  induction cs generalizing a with
  | nil =>
      rw [positions, List.findSome?_cons, endAssertion_attempt _ _ _ ok]
      rfl
  | cons u tail ih =>
      rw [positions, List.findSome?_cons, endAssertion_attempt _ _ _ ok]
      exact ih (mark m u) (ok.advance ⟨[u],rfl,rfl⟩)

def endMatcher : Matcher := ⟨endAssertion,true,false,true,false,false⟩

theorem endMatcher_test (xs : Units) :
    endMatcher.test xs ⟨.ord 0,true⟩ = ⟨.ok true, ⟨.fromBig xs.length,true⟩⟩ := by
  have init : endMatcher.offset ⟨.ord 0,true⟩ = 0 := by decide +kernel
  rw [endMatcher.writable xs _ rfl rfl, Matcher.updatedIndex, Matcher.hit, init, Matcher.probe,
    locate_start, Option.bind_some]
  change (⟨.ok (endAssertion.scan false false (decode true xs) ⟨outside,decode true xs⟩).isSome, _⟩ : Reply) = _
  simp only [endMatcher, show Case.input false xs = xs from rfl,
    endAssertion_scan false (decode true xs) outside (decode true xs)
    ⟨[],rfl,rfl⟩, Option.isSome_some, units, Nat.sub_zero]


theorem Matcher.behind_empty {r : Matcher} {xs : Units} {cell : Cell} {found : Found}
    {positive : Bool} {p : Pattern} (shape : r.plan = .behind positive p)
    (hit : r.hit xs cell = some found) : found.first = found.last := by
  obtain ⟨_,start,selected⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,path⟩ := Ordered.scan_sound selected (valid_located start)
  rw [shape, Path, Ordered.erase, Look.Matches] at path
  exact Pos.ext path.2.1 path.2.2

end ECMA.RegExp.Index
