import ObjectScriptExec
import ObjectDense
import ObjectReplay

/- Finite graphs of ordinary records and dense, fixed-length arrays.
   Only writable own data slots already present at allocation are
   assigned. In particular no operation can grow an array or write
   its length (ECMA-262 (2025) §10.4.2.1). Values are either bigint
   expressions or actual shared object references. -/
namespace ECMA.Objects.Graph
open Script (Linear constant number initialLinear)

inductive Point (α : Type) where
  | value (n : α)
  | ref (r : Ref)
  deriving DecidableEq

def Point.eval (f : α → Int) : Point α → Val
  | .value n => .big (f n)
  | .ref r => .ref r

def Point.linear : Point Locals.Expr → Point Linear
  | .value e => .value (initialLinear e)
  | .ref r => .ref r

theorem Point.value_at (p : Point Locals.Expr) (x : Int) :
    p.linear.eval (number x) = p.eval (fun e => e.eval x 0) := by
  cases p <;> simp [linear, eval]

abbrev Fields (α : Type) := List (Key × Point α)

structure Cell (α : Type) where
  proto : Option Ref := none
  fields : Fields α := []
  size : Option Nat := none
  deriving DecidableEq

def lengthDesc (n : Nat) : Descriptor :=
  ⟨.data (.prim (.num (.fromBig n))) true, false, false⟩

def lengthSlot : Option Nat → List (Key × Descriptor)
  | none => []
  | some n => [(Dense.lengthKey, lengthDesc n)]

def properties (f : α → Int) (xs : Fields α) :=
  xs.map fun (k, p) => (k, Dense.data (p.eval f))

def Cell.obj (c : Cell α) (f : α → Int) : Obj :=
  {proto := c.proto, props := properties f c.fields ++ lengthSlot c.size}

def Cell.linear (c : Cell Locals.Expr) : Cell Linear :=
  ⟨c.proto, c.fields.map (fun (k, v) => (k, v.linear)), c.size⟩

def record (fields : Fields α) : Cell α := {proto := some 0, fields}

def array (items : List (Point α)) : Cell α :=
  {proto := some 1
   fields := items.zipIdx.map fun (v, i) => (Key.index i, v)
   size := some items.length}

-- The same array layout as the other ECMA dense-array proofs.
theorem array_layout (f : α → Int) (items : List (Point α)) :
    (array items).obj f = Dense.arrayObject (some 1) (items.map (Point.eval f)) := by
  simp [array, Cell.obj, properties, List.map_map, Dense.arrayObject, lengthSlot,
    lengthDesc, Function.comp_def, List.zipIdx_map]

theorem Cell.value_at (c : Cell Locals.Expr) (x : Int) :
    c.linear.obj (number x) = c.obj (fun e => e.eval x 0) := by
  simp [linear, obj, properties, List.map_map, Function.comp_def, Point.value_at]

abbrev Store := Ref → Cell Linear
def heap (s : Store) (x : Int) : Heap := fun r => (s r).obj (number x)

def init (cells : List (Cell Locals.Expr)) : Ref → Cell Locals.Expr
  | 0 => {}
  | 1 => {proto := some 0}
  | i+2 => cells[i]?.getD {}

def start (cells : List (Cell Locals.Expr)) : Store := fun r => (init cells r).linear
def allocate (cells : List (Cell Locals.Expr)) (x : Int) : Heap :=
  fun r => (init cells r).obj (fun e => e.eval x 0)

theorem allocated (cells : List (Cell Locals.Expr)) (x : Int) :
    allocate cells x = heap (start cells) x :=
  funext fun r => ((init cells r).value_at x).symm

variable {xs : Fields Linear} {k : Key} {p : Point Linear} {s : Store} {r : Ref}

theorem lookup (x : Int) (xs : Fields Linear) (k : Key) :
    (properties (number x) xs).lookup k =
      (xs.lookup k).map (fun p => Dense.data (p.eval (number x))) := by
  induction xs with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨j, v⟩ := head
    by_cases eq : k = j
    · subst j
      simp [properties]
    · simp [properties, List.lookup, eq, Bool.beq_eq_decide_eq] at ih ⊢
      exact ih

theorem found (x : Int) (hit : (s r).fields.lookup k = some p) :
    (heap s x r).own k = some (Dense.data (p.eval (number x))) := by
  simp [heap, Cell.obj, Obj.own, List.lookup_append, lookup, hit]

theorem hidden (x : Int) (absent : (s r).fields.lookup k = none) :
    (heap s x r).own k = none ∨
      ∃ d, (heap s x r).own k = some d ∧ d.enumerable = false := by
  simp only [heap, Cell.obj, Obj.own, List.lookup_append, lookup, absent,
    Option.map_none, Option.none_or]
  cases (s r).size with
  | none => left; rfl
  | some n =>
    by_cases eq : k = Dense.lengthKey
    · subst k
      exact .inr ⟨_, List.lookup_cons_self, rfl⟩
    · left
      simp [lengthSlot, List.lookup, eq, Bool.beq_eq_decide_eq]

def replace (k : Key) (p : Point Linear) : Fields Linear → Fields Linear
  | [] => []
  | (j, v) :: rest => if k = j then (j, p) :: rest else (j, v) :: replace k p rest

theorem replace_obj (x : Int) (xs : Fields Linear) {old : Point Linear} (prev : xs.lookup k = some old)
    (tail : List (Key × Descriptor)) (p : Point Linear) :
    properties (number x) (replace k p xs) ++ tail =
      update k (Dense.data (p.eval (number x))) (properties (number x) xs ++ tail) := by
  induction xs with
  | nil => contradiction
  | cons pair rest ih =>
    obtain ⟨j, v⟩ := pair
    by_cases eq : k = j
    · subst j
      simp [replace, properties, update]
    · simp [List.lookup, eq, Bool.beq_eq_decide_eq] at prev
      simp [properties, replace, update, eq] at ih ⊢
      exact ih prev

def change (s : Store) (r : Ref) (k : Key) (p : Point Linear) : Store := fun j =>
  if j = r then {s r with fields := replace k p (s r).fields} else s j

theorem heap_change (x : Int) {old : Point Linear} (prev : (s r).fields.lookup k = some old)
    (p : Point Linear) :
    heap (change s r k p) x =
      put (heap s x) r ((heap s x r).define k (Dense.data (p.eval (number x)))) := by
  funext target
  by_cases eq : target = r
  · subst target
    rw [put_here]
    simp [heap, change, Cell.obj, Obj.define, replace_obj x _ prev]
  · rw [put_other _ _ eq]
    simp [heap, change, eq]

structure Delta where
  store : Store
  events : Int → List Event

def Delta.keep (s : Store) : Delta := ⟨s, fun _ => []⟩
def Delta.thenDo (a b : Delta) : Delta := ⟨b.store, fun x => a.events x ++ b.events x⟩
def Delta.prepend (e : Event) (d : Delta) : Delta := ⟨d.store, fun x => e :: d.events x⟩
def Delta.out (d : Delta) (x : Int) (v : α) : Finish α := ⟨heap d.store x, .ok v, d.events x⟩

def write (s : Store) (r : Ref) (k : Key) (p : Point Linear) : Option Delta := do
  let _ ← (s r).fields.lookup k
  return ⟨change s r k p, fun x => [.define r k (p.eval (number x))]⟩

def get (r : Ref) (k : Key) : Action Val := ordinaryGet Locals.noHooks 1 r k (.ref r)
def set (r : Ref) (k : Key) (v : Val) : Action Unit :=
  requireSet (ordinarySet Locals.noHooks 1 r k v (.ref r))

theorem get_value (x : Int) (hit : (s r).fields.lookup k = some p) :
    get r k (heap s x) = some ⟨heap s x, .ok (p.eval (number x)), []⟩ :=
  Dense.get_data Locals.noHooks (w := true) (e := true) (c := true) (found x hit) 0

theorem set_value (x : Int) {d : Delta} (wrote : write s r k p = some d) :
    set r k (p.eval (number x)) (heap s x) = some (d.out x ()) := by
  obtain ⟨old, hit, eq⟩ := Option.bind_eq_some_iff.mp wrote
  cases eq
  have path := Resolves.own (found x hit)
  have sent := path.writable (hooks := Locals.noHooks) (v := p.eval (number x))
    (old := old.eval (number x)) (y := r) (newDesc := Dense.data (p.eval (number x)))
    rfl (by rw [dataDescriptor, found x hit]; rfl) 0
  simp only [Delta.out, heap_change x hit]
  exact bind_ok (ys := []) sent rfl

theorem write_layout {d : Delta} (wrote : write s r k p = some d) (addr : Ref) :
    (d.store addr).size = (s addr).size ∧ (d.store addr).proto = (s addr).proto ∧
      (d.store addr).fields.map Prod.fst = (s addr).fields.map Prod.fst := by
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp wrote
  cases eq
  by_cases h : addr = r
  · subst addr
    simp only [change, ite_true, true_and]
    generalize (s r).fields = entries
    induction entries with
    | nil => rfl
    | cons pair rest ih =>
      obtain ⟨j, v⟩ := pair
      rw [replace]
      split <;> simp [ih]
  · simp [change, h]

end ECMA.Objects.Graph
