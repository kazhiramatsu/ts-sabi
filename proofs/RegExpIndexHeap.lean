import RegExpIndexSeries
import ObjectLaws

namespace ECMA.RegExp.Index
open JSText

open Objects

/- A genuine RegExp has a non-configurable, non-enumerable lastIndex
   own data property. Link the pure transition to ordinary internal methods,
   allowing aliases and otherwise arbitrary heaps and prototype chains. -/
def indexKey : Key := .str [108,97,115,116,73,110,100,101,120]

def Cell.descriptor (cell : Cell) : Descriptor :=
  ⟨.data (.prim (.num cell.lastIndex)) cell.writable,false,false⟩

def install (s : Heap) (x : Ref) (cell : Cell) : Heap :=
  put s x ((s x).define indexKey cell.descriptor)

def Matcher.afterGet (r : Matcher) (hooks : Hooks) (x : Ref) (xs : Units) : Val → Action Bool
  | .prim (.num old) =>
      let cell : Cell := ⟨old,true⟩
      let out := (r.hit xs cell).isSome
      if r.stateful then do
        let next := Val.prim (.num (JSNumber.fromBig (r.updatedIndex xs cell)))
        requireSet (ordinarySet hooks 1 x indexKey next (.ref x))
        ret out
      else ret out
  | _ => unsupported

def Matcher.invoke (r : Matcher) (hooks : Hooks) (x : Ref) (xs : Units) : Action Bool :=
  ordinaryGet hooks 1 x indexKey (.ref x) >>= r.afterGet hooks x xs

variable {s : Heap} {x y : Ref} {cell : Cell}

theorem installed (s : Heap) (x : Ref) (cell : Cell) :
    (install s x cell x).own indexKey = some cell.descriptor := by
  simp [install]

theorem installed_other (s : Heap) (x : Ref) (cell : Cell) (ne : y ≠ x) :
    install s x cell y = s y := by simp [install, ne]

theorem installed_key (s : Heap) (x : Ref) (cell : Cell) {k : Key} (ne : k ≠ indexKey) :
    (install s x cell x).own k = (s x).own k := by
  rw [install, put_here, Obj.own_other _ ne]

theorem read_cell (hooks : Hooks) (own : (s x).own indexKey = some cell.descriptor) :
    ordinaryGet hooks 1 x indexKey (.ref x) s = some ⟨s, .ok (.prim (.num cell.lastIndex)), []⟩ := by
  exact (Resolves.own own).get 0

theorem write_cell (hooks : Hooks) (own : (s x).own indexKey = some cell.descriptor)
    (allowed : cell.writable = true) (n : JSNumber) :
    requireSet (ordinarySet hooks 1 x indexKey (.prim (.num n)) (.ref x)) s =
      some ⟨install s x ⟨n,true⟩, .ok (), [.define x indexKey (.prim (.num n))]⟩ := by
  have data : cell.descriptor.kind = .data (.prim (.num cell.lastIndex)) true := by
    simp [Cell.descriptor, allowed]
  have update : dataDescriptor (s x) indexKey (.prim (.num n)) =
      some (Cell.descriptor ⟨n,true⟩) := by
    simp [dataDescriptor, own, Cell.descriptor, allowed]
  have set := (Resolves.own own).writable (hooks := hooks) data update 0
  exact bind_ok (next := fun b => if b then ret () else typeError)
    (ys := []) (u := install s x ⟨n,true⟩) (r := .ok ()) set rfl

theorem Matcher.invoke_writable (r : Matcher) (hooks : Hooks) (xs : Units)
    (own : (s x).own indexKey = some cell.descriptor)
    (active : r.stateful = true) (allowed : cell.writable = true) :
    r.invoke hooks x xs s = some ⟨install s x (r.test xs cell).cell,
      .ok (r.hit xs cell).isSome, [.define x indexKey (.prim (.num (r.test xs cell).cell.lastIndex))]⟩ := by
  rw [r.writable xs cell active allowed]
  refine bind_ok (read_cell hooks own) ?_
  simp only [afterGet, active, ite_true]
  cases cell with
  | mk old writable =>
      obtain rfl : writable = true := allowed
      exact bind_ok (ys := []) (write_cell hooks own rfl _) rfl

theorem Matcher.invoke_locked (r : Matcher) (hooks : Hooks) (xs : Units)
    (own : (s x).own indexKey = some cell.descriptor)
    (active : r.stateful = true) (frozen : cell.writable = false) :
    r.invoke hooks x xs s = some ⟨s, .error (.error .typeError), []⟩ := by
  have data : cell.descriptor.kind = .data (.prim (.num cell.lastIndex)) false := by
    simp [Cell.descriptor, frozen]
  refine bind_ok (read_cell hooks own) ?_
  simp only [afterGet, active, ite_true]
  exact bind_error ((Resolves.own own).readonly data 0) _

theorem Matcher.invoke_plain (r : Matcher) (hooks : Hooks) (xs : Units)
    (own : (s x).own indexKey = some cell.descriptor) (plain : r.stateful = false) :
    r.invoke hooks x xs s = some ⟨s, .ok (r.hit xs cell).isSome, []⟩ := by
  refine bind_ok (read_cell hooks own) ?_
  simp only [afterGet, plain, Bool.false_eq_true, ite_false]
  rfl


def Matcher.invokeMany (r : Matcher) (hooks : Hooks) (x : Ref) (xs : Units) :
    Nat → Action Bool
  | 0 => r.invoke hooks x xs
  | n + 1 => do
      let _ ← r.invoke hooks x xs
      r.invokeMany hooks x xs n

theorem Matcher.heap_series (r : Matcher) (hooks : Hooks) (xs : Units) (n : Nat)
    (own : (s x).own indexKey = some cell.descriptor)
    (active : r.stateful = true) (allowed : cell.writable = true) :
    ∃ final b events, r.invokeMany hooks x xs n s = some ⟨final, .ok b, events⟩ ∧
      (r.tests xs n cell).result = .ok b ∧ events.length = n + 1 ∧
      (final x).own indexKey = some (r.tests xs n cell).cell.descriptor ∧
      (∀ y, y ≠ x → final y = s y) ∧
      (∀ k, k ≠ indexKey → (final x).own k = (s x).own k) := by
  induction n generalizing s cell with
  | zero =>
      refine ⟨_,_,_, r.invoke_writable hooks xs own active allowed,
        ?_, rfl, installed .., fun _ ne => installed_other _ _ _ ne,
        fun _ ne => installed_key _ _ _ ne⟩
      rw [tests, r.writable xs cell active allowed]
  | succ n ih =>
      have first := r.invoke_writable hooks xs own active allowed
      let next := (r.test xs cell).cell
      have write : next.writable = true := by
        unfold next
        rw [r.writable xs cell active allowed]
      obtain ⟨last,b,events,out,retVal,count,property,refs,keys⟩ :=
        ih (installed s x next) write
      have reduce : r.tests xs (n+1) cell = r.tests xs n next := by
        rw [tests]
        have ok : (r.test xs cell).result = .ok (r.hit xs cell).isSome := by
          rw [r.writable xs cell active allowed]
        simp only [ok, next]
      rw [reduce]
      refine ⟨last,b,_, bind_ok (next := fun _ => r.invokeMany hooks x xs n) first out,
        retVal, by simp [count], property, ?_, ?_⟩
      · intro y ne
        exact (refs y ne).trans (installed_other _ _ _ ne)
      · intro k ne
        exact (keys k ne).trans (installed_key _ _ _ ne)

end ECMA.RegExp.Index
