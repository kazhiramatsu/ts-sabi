import ObjectCollections
import ObjectDefine
import ObjectLocalSpec

/- A closed computed-name class example. Each Symbol() call gets a
   fresh identity even when both descriptions are the same. Class
   fields are enumerable own data. The setters live on the other
   class's prototype. The realm provides the unmodified intrinsics. -/
namespace ECMA.Objects.Computed
open Classes (realm parent derived)
open Locals (noHooks)

-- The two symbols are created in this order. Class field order is an
-- independent choice, and determines their relative order in ownKeys.
def leftKey : Key := .sym 0
def rightKey : Key := .sym 1
def valueKey := Classes.key
def indexKey : Key := .str [50] -- "2"
def totalKey : Key := .str [116,111,116,97,108]

theorem fresh_symbols : leftKey ≠ rightKey := by decide

inductive Change where
  | bump (byValue : Int)
  | hide
  deriving DecidableEq

structure Program where
  leftFirst : Bool
  left : Int
  right : Int
  initial : Int
  index : Int
  start : Int
  factor : Int
  enumerable : Bool
  change : Change
  deriving DecidableEq

private def entry (k : Key) (v : Int) : Key × Descriptor :=
  (k, ⟨.data (.big v) true, true, true⟩)

private def setter (k : Key) (fn : Ref) : Key × Descriptor :=
  (k, ⟨.accessor none (some fn), false, true⟩)

private def setters :=
  [setter leftKey 10, setter rightKey 11, setter valueKey 12, setter indexKey 13]

def Program.fields (p : Program) : List (Key × Descriptor) :=
  let a := entry leftKey p.left
  let b := entry rightKey p.right
  [if p.leftFirst then a else b, entry valueKey p.initial,
    if p.leftFirst then b else a, entry indexKey p.index]

def Program.symbols (p : Program) :=
  if p.leftFirst then [leftKey, rightKey] else [rightKey, leftKey]

def Program.keys (p : Program) := [indexKey, valueKey] ++ p.symbols

theorem Program.key_order (p : Program) :
    Obj.ownKeys {props := p.fields} = p.keys := by
  unfold keys fields symbols
  cases p.leftFirst <;> rfl'

private def link (s : Heap) :=
  let lower := linkClass s realm parent .base
  let upper := linkClass lower realm derived .base
  let proto := upper derived.prototype
  put upper derived.prototype {proto with props := proto.props ++ setters}

-- The empty default constructors have no user code. Their fields are
-- fresh, distinct names, so creating the fields in order yields these
-- property lists. Neither class nor any instance escapes the operation.
private def allocate (s : Heap) (fresh : Ref) (cls : ClassRefs)
    (fields : List (Key × Descriptor)) : Heap :=
  let t := newInstance s fresh cls
  put t fresh {t fresh with props := fields}

def Program.packet (p : Program) (s : Heap) : Heap := allocate (link s) 6 parent p.fields
def Program.sink (p : Program) (s : Heap) : Heap := allocate s 7 derived [entry totalKey p.start]

private def read (obj : Ref) (k : Key) : Action Int := do
  let .prim (.big n) ← ordinaryGet noHooks 1 obj k (.ref obj) | unsupported
  return n

private def write (obj : Ref) (k : Key) (v : Int) :=
  requireSet (ordinarySet noHooks 1 obj k (.big v) (.ref obj))

def Program.getter (p : Program) (x : Int) : Action Val := do
  match p.change with
  | .bump byValue => write 6 leftKey ((← read 6 leftKey) + byValue)
  | .hide =>
    let _ ← Define.Method.object.invoke 6 leftKey {enumerable := some false}
    ret ()
  ret (.big x)

def Program.hooks (p : Program) (x : Int) : Hooks
  | 9, .ref 6, [] => p.getter x
  | 10, .ref 7, [.prim (.big v)] | 11, .ref 7, [.prim (.big v)]
  | 12, .ref 7, [.prim (.big v)] | 13, .ref 7, [.prim (.big v)] => do
    write 7 totalKey ((← read 7 totalKey) * p.factor + v)
    ret .undef
  | _, _, _ => unsupported

def Program.assign (p : Program) (x : Int) : Action Val := fun s =>
  objectAssign (ordinary (p.hooks x) 2) 7 [.ref 6] (p.sink s)

def Program.spread (p : Program) (x : Int) : Action Unit := do
  let .copy props ← Collections.Op.spread.run (p.hooks x) 1 6 | unsupported
  fun s => some ⟨put s 8 {proto := some 0, props}, .ok (), []⟩

private def leftOrZero : Action Int := do
  match ← ordinaryGet noHooks 2 8 leftKey (.ref 8) with
  | .prim (.big n) => ret n
  | .prim .undef => ret 0
  | _ => unsupported

def Program.action (p : Program) (x : Int) : Action Val := do
  let _ ← Define.Method.object.invoke 6 valueKey
    {enumerable := some p.enumerable, getter := some (some 9)}
  let .ref target ← p.assign x | unsupported
  p.spread x
  let total ← read target totalKey
  let left ← leftOrZero
  let right ← read 8 rightKey
  ret (.big (total + left + right))

def Program.invoke (p : Program) (x : Int) : Action Val :=
  fun s => p.action x (p.packet s)

structure Observation where
  input : Int
  result : Int
  total : Int
  left : Option Int
  right : Int
  calls : String
  deriving DecidableEq, Repr

private def callName : Event → Option String
  | .call 9 _ _ => some "get"
  | .call 10 _ _ => some "left"
  | .call 11 _ _ => some "right"
  | .call 12 _ _ => some "value"
  | .call 13 _ _ => some "2"
  | .call .. => some "unknown"
  | _ => none

def calls (events : List Event) := String.intercalate "," (events.filterMap callName)

structure Snapshot where
  observed : Observation
  sourceKeys : List Key
  copiedKeys : List Key
  sourceLeft : Int
  leftVisible : Bool
  valueVisible : Bool
  copiedIndex : Int
  copiedValue : Option Int
  deriving DecidableEq, Repr

private def data (o : Obj) (k : Key) : Option (Option Int) :=
  match o.own k with
  | none => some none
  | some ⟨.data (.prim (.big v)) true, true, true⟩ => some (some v)
  | _ => none

private def checkSetter (o : Obj) (k : Key) (id : Ref) : Bool :=
  match o.own k with
  | some ⟨.accessor none (some fn), false, true⟩ => id == fn
  | _ => false

-- Check descriptor kind, attributes, receiver shape, key order, and
-- the copied values. A successful assignment writes total through
-- inherited setters. A spread creates ordinary own data descriptors.
def extract (x : Int) (out : Finish Val) : Option Snapshot := do
  let .ok (.prim (.big result)) := out.result | none
  let source := out.heap 6
  let sink := out.heap 7
  let copy := out.heap 8
  let proto := out.heap derived.prototype
  _root_.guard (source.proto == some parent.prototype && sink.proto == some derived.prototype &&
    copy.proto == some 0 && sink.ownKeys == [totalKey] &&
    checkSetter proto leftKey 10 && checkSetter proto rightKey 11 &&
    checkSetter proto valueKey 12 && checkSetter proto indexKey 13)
  let some total ← data sink totalKey | none
  let some ⟨.accessor (some 9) none, exposed, true⟩ := source.own valueKey | none
  let some ⟨.data (.prim (.big before)) true, visible, true⟩ := source.own leftKey | none
  let left ← data copy leftKey
  let some right ← data copy rightKey | none
  let some index ← data copy indexKey | none
  let named ← data copy valueKey
  return ⟨⟨x, result, total, left, right, calls out.events⟩, source.ownKeys, copy.ownKeys,
    before, visible, exposed, index, named⟩

-- Source descriptor changes are visible to the rest of each pass.
-- Both algorithms snapshot own keys first and recheck enumerability.
def Program.firstLeft (p : Program) : Option Int :=
  if p.enumerable then match p.change with
    | .bump n => some (p.left + n)
    | .hide => none
  else some p.left

def Program.copiedLeft (p : Program) : Option Int :=
  if p.enumerable then match p.change with
    | .bump n => some (p.left + n + n)
    | .hide => none
  else some p.left

def Program.total (p : Program) (x : Int) :=
  let afterIndex := p.start * p.factor + p.index
  let next := if p.enumerable then afterIndex * p.factor + x else afterIndex
  match p.firstLeft with
  | none => next * p.factor + p.right
  | some l =>
    if p.leftFirst then (next * p.factor + l) * p.factor + p.right
    else (next * p.factor + p.right) * p.factor + l

def Program.callOrder (p : Program) : String :=
  if !p.enumerable then
    if p.leftFirst then "2,left,right" else "2,right,left"
  else if p.firstLeft.isNone then "2,get,value,right,get"
  else if p.leftFirst then "2,get,value,left,right,get" else "2,get,value,right,left,get"

def Program.observe (p : Program) (x : Int) : Observation :=
  let sum := p.total x
  ⟨x, sum + p.copiedLeft.getD 0 + p.right, sum, p.copiedLeft, p.right, p.callOrder⟩

def Program.copyKeys (p : Program) :=
  [indexKey] ++ (if p.enumerable then [valueKey] else []) ++
    (if p.copiedLeft.isSome then p.symbols else [rightKey])

def Program.snapshot (p : Program) (x : Int) : Snapshot :=
  ⟨p.observe x, p.keys, p.copyKeys, p.copiedLeft.getD p.left, p.copiedLeft.isSome,
    p.enumerable, p.index, if p.enumerable then some x else none⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
theorem Program.snapshot_correct (p : Program) (x : Int) (s : Heap) (ok : Locals.Realm s) :
    (p.invoke x s).bind (extract x) = some (p.snapshot x) := by
  rw [← ok.fixed]
  obtain ⟨order, _, _, _, _, _, _, visible, change⟩ := p
  cases order <;> cases visible <;> cases change <;> rfl'

theorem Program.executed (p : Program) (x : Int) (s : Heap) (ok : Locals.Realm s) :
    ∃ out, p.invoke x s = some out ∧ extract x out = some (p.snapshot x) :=
  Option.bind_eq_some_iff.mp (p.snapshot_correct x s ok)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
theorem Program.outside (p : Program) (x : Int) (s : Heap) (ok : Locals.Realm s) (i : Nat) :
    (p.invoke x s).map (fun out => out.heap (i + 9)) = some (s (i + 9)) := by
  rw [← ok.fixed]
  obtain ⟨order, _, _, _, _, _, _, visible, change⟩ := p
  cases order <;> cases visible <;> cases change <;> rfl'

set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
theorem Program.prototypes (p : Program) (x : Int) (s : Heap) (ok : Locals.Realm s) :
    (p.invoke x s).map (fun out => (out.heap 0, out.heap 1)) = some (s 0, s 1) := by
  rw [← ok.fixed]
  obtain ⟨order, _, _, _, _, _, _, visible, change⟩ := p
  cases order <;> cases visible <;> cases change <;> rfl'

theorem Program.frame (p : Program) (x : Int) (s : Heap) (ok : Locals.Realm s)
    {out : Finish Val} (ran : p.invoke x s = some out) : Locals.Frame s out.heap := by
  intro i outside
  rcases outside with small | large
  · have eq := p.prototypes x s ok
    rw [ran] at eq
    have both := Option.some.inj eq
    cases i with
    | zero => exact congrArg Prod.fst both
    | succ i =>
      cases i with
      | zero => exact congrArg Prod.snd both
      | succ i => exact False.elim (Nat.not_lt_of_le (Nat.le_add_left 2 i) small)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' large
    have eq := p.outside x s ok n
    rw [ran] at eq
    exact Option.some.inj eq

end ECMA.Objects.Computed
