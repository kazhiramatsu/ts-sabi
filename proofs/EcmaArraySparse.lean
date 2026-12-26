import EcmaArray
import Membership

/- ECMA-262 (2025) §§6.1.7, 10.4.2.1 and 10.4.2.4. A sparse array has
   a uint32 length and its own numeric data properties. The prototype
   contributes no numeric properties, getters or setters. The receiver is
   the array itself. Proxies, accessor descriptors, object conversions and
   arbitrary string properties are outside this extension. Writes and
   deletes are strict. State is retained even after an abrupt completion. -/
namespace ECMA.Arrays.Sparse
open Primitive

abbrev maxLength : Nat := 4294967295

-- A numeric property key need not be an array index. Both signed zeros
-- are the key 0. NaN, infinities and fractional numbers are ordinary keys.
inductive Key where
  | nat (n : Nat)
  | other (x : JSNumber)
  deriving DecidableEq

def Key.numeric (x : JSNumber) : Key :=
  match x.index? with
  | some i => .nat i
  | none => .other x

def Key.bound : Key → Nat
  | .nat n => if n < maxLength then n + 1 else 0
  | .other _ => 0

theorem Key.bounded (k : Key) : k.bound ≤ maxLength := by
  cases k with
  | other => exact Nat.zero_le _
  | nat => rw [bound]; split <;> omega

theorem Key.at_index {x : JSNumber} {i : Nat} :
    numeric x = .nat i ↔ x.Position i := by
  rw [← JSNumber.position_iff, numeric]
  cases x.index? <;> simp

theorem Key.of_natural (i : Nat) (h : i ≤ 2 ^ 53) :
    numeric (.fromBig i) = .nat i := by
  rw [numeric, JSNumber.length_index i h]

theorem Key.zero : numeric .negZero = numeric (.ord 0) := by decide +kernel

structure Cell where
  value : Value
  writable : Bool := true
  configurable : Bool := true

structure State where
  length : Nat
  slots : Key → Option Cell
  writable : Bool := true
  extensible : Bool := true
  -- Cached successor of the largest non-configurable index, or 0.
  -- The invariant below makes this exact. No iteration over holes.
  barrier : Nat := 0

def State.dense (xs : List Value) : State where
  length := xs.length
  slots
    | .nat n => xs[n]?.map fun v => { value := v }
    | .other _ => none

def State.has (s : State) (k : Key) := (s.slots k).isSome

def State.get (s : State) (k : Key) := ((s.slots k).map Cell.value).getD .undef

def State.number (s : State) : JSNumber := .fromBig s.length

def State.atIndex (s : State) (x : JSNumber) : Value :=
  match x.offset with
  | .below | .above => .undef
  | .integer i =>
    let n := if i < 0 then (s.length : Int) + i else i
    if n < 0 || (s.length : Int) ≤ n then .undef else s.get (.nat n.toNat)

structure Valid (s : State) : Prop where
  length : s.length ≤ maxLength
  bounded : ∀ k cell, s.slots k = some cell → k.bound ≤ s.length
  below : s.barrier ≤ s.length
  locked : ∀ k cell, s.slots k = some cell → cell.configurable = false → k.bound ≤ s.barrier
  reached : s.barrier ≠ 0 → ∃ k cell, s.slots k = some cell ∧ cell.configurable = false ∧
    k.bound = s.barrier

structure Completion where
  state : State
  error : Option Error

def done (s : State) : Completion := ⟨s, none⟩

def failed (s : State) (e : Error) : Completion := ⟨s, some e⟩

def Completion.bind (out : Completion) (next : State → Completion) :=
  match out.error with
  | some _ => out
  | none => next out.state

def State.replace (s : State) (k : Key) (c : Option Cell) : State :=
  { s with slots := fun j => if j = k then c else s.slots j }

def State.put (s : State) (k : Key) (c : Cell) : State :=
  { s.replace k (some c) with length := max s.length k.bound }

def State.write (s : State) (k : Key) (v : Value) : Completion :=
  if s.length < k.bound && !s.writable then failed s .typeError
  else
    match s.slots k with
    | some cell =>
      if cell.writable then done (s.put k { cell with value := v })
      else failed s .typeError
    | none =>
      if s.extensible then done (s.put k { value := v })
      else failed s .typeError

def State.erase (s : State) (k : Key) : Completion :=
  if (s.slots k).all Cell.configurable then done (s.replace k none)
  else failed s .typeError

-- A setup operation for an existing data property. Once locked, it
-- cannot be deleted or made configurable again by a subsequent action.
def State.pin (s : State) (k : Key) : State :=
  match s.slots k with
  | none => s
  | some cell =>
    { s.replace k (some { cell with configurable := false }) with
      barrier := max s.barrier k.bound }

def State.cut (s : State) (n : Nat) (freeze : Bool) : State :=
  { s with
    length := n
    writable := s.writable && !freeze
    slots := fun k => if k.bound ≤ n then s.slots k else none }

-- With ordinary data properties a descending deletion pass has no
-- callbacks. On failure the blocking element remains, all higher array
-- indices have gone, and a requested read-only length takes effect.
def State.resize (s : State) (n : Nat) (freeze : Bool := false) : Completion :=
  if maxLength < n then failed s .rangeError
  else if !s.writable then
    if n = s.length then done s else failed s .typeError
  else if n < s.barrier then failed (s.cut s.barrier freeze) .typeError
  else done (s.cut n freeze)

-- For Number input the ToUint32/SameValueZero check accepts precisely
-- integral values from 0 to 2^32-1, including negative zero.
def length? (x : JSNumber) := x.index?.filter (· ≤ maxLength)

def State.defineLength (s : State) (x : JSNumber) (freeze : Bool) : Completion :=
  match length? x with
  | some n => s.resize n freeze
  | none => failed s .rangeError

-- Ordinary [[Set]] rejects a non-writable property before ArraySetLength
-- runs, even when the incoming value already equals the old length.
def State.assignLength (s : State) (x : JSNumber) : Completion :=
  if s.writable then s.defineLength x false else failed s .typeError

def State.assignPrimitive (s : State) (x : Value) : Option Completion :=
  if !s.writable then some (failed s .typeError)
  else match x with
  | .sym _ | .big _ => some (failed s .typeError)
  | _ => (number? x).map s.assignLength

end ECMA.Arrays.Sparse
