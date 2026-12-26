import TypeApplication
import Numeral

/- Closed argument and result projections. A construct signature belongs
   to a different family from an ordinary call signature. No overloads,
   implicit this, or generic instantiation enter this reader. -/
namespace Source.CallableType

def builtin (w : List Nat) : Bool :=
  ["ReturnType","InstanceType","Parameters","ConstructorParameters"].any fun n => w == letters n

private def parameters (args : List Item) : Option (List (List Item)) := do
  if args.isEmpty then return []
  (args.splitOnP (Item.atCode 44)).mapM fun a => do
    let [.word name,.punct 58,.word ty] := a | none
    guard (name != letters "this")
    return [Item.word ty]

private def form (construct : Bool) (args : List Item) (result : List Nat) : Option CallableType :=
  (parameters args).map fun ps => ⟨construct,ps,[.word result]⟩

private def member : List Item → Option CallableType
  | [.group 40 args, .punct 58, .word result] => form false args result
  | [.word ctor,.group 40 args, .punct 58, .word result] =>
    if ctor == letters "new" then form true args result else none
  | _ => none

def parse : List Item → Option CallableType
  | [.group 40 args,.arrow,.word result] => form false args result
  | [.word ctor,.group 40 args,.arrow,.word result] =>
    if ctor == letters "new" then form true args result else none
  | [.group 123 items] =>
    member (if items.getLast?.any (Item.atCode 59) then items.dropLast else items)
  | _ => none

structure Projection where
  construct : Bool
  index : Option Nat
  query : Bool
  name : List Nat

private def accessor (op : List Nat) (query : Bool) (name : List Nat) :
    List Item → Option Projection
  | [] => do
    guard (op == letters "ReturnType" || op == letters "InstanceType")
    return ⟨op == letters "InstanceType",none,query,name⟩
  | [.group 91 [.word key]] => do
    guard (op == letters "Parameters" || op == letters "ConstructorParameters")
    guard (!key.isEmpty && decide (key.length ≤ 10))
    return ⟨op == letters "ConstructorParameters",some (← Numeral.scan 10 0 key),query,name⟩
  | _ => none

def projection : List Item → Option Projection
  | .word op :: .punct 60 :: .word name :: .punct 62 :: rest =>
    accessor op false name rest
  | .word op :: .punct 60 :: .word kw :: .word name :: .punct 62 :: rest =>
    if kw == letters "typeof" then accessor op true name rest else none
  | _ => none

def queryName : List Item → Option (List Nat)
  | [.word kw,.word name] => if kw == letters "typeof" then some name else none
  | _ => none

def Projection.select (p : Projection) (f : CallableType) : Option (List Item) :=
  if p.construct = f.construct then
    match p.index with
    | none => some f.result
    | some i => f.params[i]?
  else none

theorem selection_iff (p : Projection) (f : CallableType) (ty : List Item) :
    p.select f = some ty ↔ p.construct = f.construct ∧
      ((p.index = none ∧ f.result = ty) ∨ ∃ i, p.index = some i ∧ f.params[i]? = some ty) := by
  cases h : p.index <;> by_cases same : p.construct = f.construct <;>
    simp [Projection.select,h,same]

theorem parameter_origin {p : Projection} {f : CallableType} {ty : List Item}
    (found : p.select f = some ty) {i : Nat} (atPos : p.index = some i) :
    i < f.params.length ∧ f.params[i]? = some ty := by
  have h := (selection_iff p f ty).mp found
  simp [atPos] at h
  exact ⟨(List.getElem?_eq_some_iff.mp h.2).choose,h.2⟩

end Source.CallableType
