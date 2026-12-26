import EcmaRules
import NativeArray
import Relative
import EndIndex

/- ECMA-262 (2025) §§6.1.7, 10.4.2 and 23.1.3.1.
   Read-only dense Arrays consist of own data properties 0..length-1.
   The prototype chain has no additional numeric properties or accessors,
   and Array.prototype.at is unchanged. Array identity, mutation, proxies,
   holes, named expando properties and exotic receivers are outside this
   extension. A stored undefined and a missing own property remain distinct
   until Get supplies the default value. -/
namespace ECMA.Arrays
open Primitive

abbrev Dense := List Value

def Valid (xs : Dense) : Prop :=
  xs.length < NativeArray.limit ∧ ∀ x ∈ xs, x.Valid

def size (xs : Dense) : JSNumber := .fromBig xs.length

-- 2^32 - 1 is an ordinary property name, never an array index.
def own (xs : Dense) (n : Nat) : Option Value :=
  if n < 4294967295 then xs[n]? else none

-- Numeric -0 converts to the key "0". Fractional and infinite numbers,
-- NaN, and negative numbers have no indexed own property.
def property? (xs : Dense) (x : JSNumber) : Option Value :=
  x.index?.bind (own xs)

-- Use the specification's signed calculation before conversion to Nat.
-- This is independent of the TS interpreter's Offset.at? implementation.
def relative? (xs : Dense) (x : JSNumber) : Option Value :=
  match x.offset with
  | .below | .above => none
  | .integer j =>
    let k := if 0 ≤ j then j else (xs.length : Int) + j
    if k < 0 || (xs.length : Int) ≤ k then none else own xs k.toNat

inductive Read where
  | length
  | index (key : JSNumber)
  | atIndex (key : JSNumber)
  deriving DecidableEq

def run (xs : Dense) : Read → Value
  | .length => .num (size xs)
  | .index x => (property? xs x).getD .undef
  | .atIndex x => (relative? xs x).getD .undef

-- The relational specification does not mention the interpreter.
def Selects (xs : Dense) (q : Read) (n : Nat) : Prop :=
  n < xs.length ∧ match q with
    | .length => False
    | .index x => x.Position n
    | .atIndex x =>
      x.offset = .integer n ∨ x.offset = .integer ((n : Int) - xs.length)

inductive Reads (xs : Dense) : Read → Value → Prop where
  | length : Reads xs .length (.num (.fromBig xs.length))
  | hit {q n v} (key : Selects xs q n) (found : xs[n]? = some v) : Reads xs q v
  | miss {q} (element : q ≠ .length) (missing : ¬∃ n, Selects xs q n) : Reads xs q .undef

theorem exact_length (xs : Dense) (valid : Valid xs) :
    (size xs).toBig? = some (Int.ofNat xs.length) :=
  NativeArray.length_exact xs (decide_eq_true valid.1)

theorem own_eq (xs : Dense) (len : xs.length < NativeArray.limit) (n : Nat) :
    own xs n = xs[n]? := by
  unfold own
  split
  · rfl
  · unfold NativeArray.limit at len
    exact (List.getElem?_eq_none (by omega)).symm

theorem property_eq (xs : Dense) (len : xs.length < NativeArray.limit) (x : JSNumber) :
    property? xs x = x.index?.bind (fun i => xs[i]?) := by
  rw [property?, funext (own_eq xs len)]

theorem relative_eq (xs : Dense) (len : xs.length < NativeArray.limit) (x : JSNumber) :
    relative? xs x = Offset.at? xs x.offset := by
  unfold relative?
  cases x.offset with
  | above | below => rfl
  | integer j =>
    simp only [own_eq xs len, Offset.at?, Offset.relative, Bool.or_eq_true,
      decide_eq_true_eq]
    by_cases positive : 0 ≤ j
    · simp only [positive, Int.not_lt.mpr positive, false_or, ↓reduceIte]
      split
      · exact (List.getElem?_eq_none (by omega)).symm
      · rfl
    · simp only [positive, Int.lt_of_not_ge positive, ↓reduceIte]
      split <;> split <;> first | rfl | omega

theorem property_iff {xs : Dense} (len : xs.length < NativeArray.limit) (x : JSNumber) (v : Value) :
    property? xs x = some v ↔ ∃ n, Selects xs (.index x) n ∧ xs[n]? = some v := by
  rw [property_eq xs len, Option.bind_eq_some_iff]
  simp only [JSNumber.position_iff, Selects]
  constructor
  · rintro ⟨i, key, hit⟩
    exact ⟨i, ⟨(List.getElem?_eq_some_iff.mp hit).choose, key⟩, hit⟩
  · rintro ⟨i, ⟨_, key⟩, hit⟩
    exact ⟨i, key, hit⟩

theorem relative_iff {xs : Dense} (len : xs.length < NativeArray.limit) (x : JSNumber) (v : Value) :
    relative? xs x = some v ↔ ∃ n, Selects xs (.atIndex x) n ∧ xs[n]? = some v := by
  rw [relative_eq xs len, Offset.at_iff]
  constructor
  · rintro ⟨i, hit, key⟩
    exact ⟨i, ⟨(List.getElem?_eq_some_iff.mp hit).choose, key⟩, hit⟩
  · rintro ⟨i, ⟨_, key⟩, hit⟩
    exact ⟨i, hit, key⟩

private theorem element_iff {xs : Dense} {q : Read} (op : q ≠ .length)
    (o : Option Value)
    (spec : ∀ v, o = some v ↔ ∃ n, Selects xs q n ∧ xs[n]? = some v) (v : Value) :
    Reads xs q v ↔ o.getD .undef = v := by
  constructor
  · intro read
    cases read with
    | length => contradiction
    | hit key found => rw [(spec _).mpr ⟨_, key, found⟩]; rfl
    | miss _ absent =>
      cases h : o with
      | none => rfl
      | some x =>
        obtain ⟨n, key, _⟩ := (spec x).mp h
        exact (absent ⟨n, key⟩).elim
  · rintro rfl
    cases h : o with
    | none =>
      apply Reads.miss op
      rintro ⟨n, key⟩
      have yes := (spec _).mpr ⟨n, key, List.getElem?_eq_getElem key.1⟩
      rw [h] at yes
      contradiction
    | some x =>
      obtain ⟨_, key, found⟩ := (spec x).mp h
      exact .hit key found

theorem reads_iff {xs : Dense} (len : xs.length < NativeArray.limit) (q : Read) (v : Value) :
    Reads xs q v ↔ run xs q = v := by
  cases q with
  | length =>
    constructor
    · intro read
      cases read with
      | length => rfl
      | hit key _ => exact False.elim key.2
      | miss => contradiction
    · rintro rfl
      exact .length
  | index i => exact element_iff (by simp) _ (property_iff len i) v
  | atIndex i => exact element_iff (by simp) _ (relative_iff len i) v

theorem Reads.unique {xs : Dense} {q : Read} {v w : Value} (len : xs.length < NativeArray.limit)
    (a : Reads xs q v) (b : Reads xs q w) : v = w :=
  ((reads_iff len _ _).mp a).symm.trans ((reads_iff len _ _).mp b)

theorem Reads.valid {xs : Dense} {q : Read} {v : Value} (ok : Valid xs)
    (read : Reads xs q v) : v.Valid := by
  cases read with
  | length => exact JSNumber.valid_fromBig _
  | hit _ found => exact ok.2 _ (List.mem_of_getElem? found)
  | miss => trivial

theorem read_total (xs : Dense) (ok : Valid xs) (q : Read) :
    Reads xs q (run xs q) ∧ (run xs q).Valid := by
  have read := (reads_iff ok.1 q _).mpr rfl
  exact ⟨read, read.valid ok⟩

theorem index_agrees_at {xs : Dense} (len : xs.length < NativeArray.limit)
    (i : JSNumber) (inside : i.inBounds xs.length = true) :
    run xs (.index i) = run xs (.atIndex i) := by
  obtain ⟨k, hi, _⟩ := (i.bounds_iff xs.length).mp inside
  rw [run, run, property_eq xs len, relative_eq xs len, (i.position_iff k).mpr hi,
    i.offset_position k hi, Offset.at_nat]
  rfl

theorem index_outside {xs : Dense} (len : xs.length < NativeArray.limit)
    (i : JSNumber) (outside : i.inBounds xs.length = false) :
    run xs (.index i) = .undef := by
  apply (reads_iff len _ _).mp
  apply Reads.miss (by simp)
  rintro ⟨n, small, key⟩
  have yes := (i.bounds_iff xs.length).mpr ⟨n, key, small⟩
  rw [outside] at yes
  contradiction

end ECMA.Arrays
