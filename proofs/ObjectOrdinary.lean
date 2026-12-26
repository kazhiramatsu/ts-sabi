import ObjectModel

/- Ordinary object internal methods, ECMA-262 (2025), §§10.1.2, 10.1.8,
   10.1.9 and 10.1.11. Only calls to the provided functions can run
   user code. A chain budget bounds the visited objects, never the number
   of possible initial states. Exhaustion means no rule applies here. -/
namespace ECMA.Objects

namespace Key

def digits : Nat → Nat → List UInt16 → List UInt16
  | 0, _, tail => tail
  | fuel + 1, n, tail =>
    let acc := (48 + n % 10).toUInt16 :: tail
    if n < 10 then acc else digits fuel (n / 10) acc

def index (n : Nat) : Key := .str (digits (n+1) n [])

-- Keep the complete digit scan and spelling check reducible by the kernel.
-- The bound also limits work for arbitrary UTF-16 property names.
def scanIndex : Nat → List UInt16 → Option Nat
  | n, [] => some n
  | n, u :: rest =>
    let d := u.toNat
    if 48 ≤ d && d ≤ 57 && n < 429496730 then
      scanIndex (10 * n + d - 48) rest
    else none

def arrayIndex : Key → Option Nat
  | .sym _ => none
  | .str s => do
    let n ← scanIndex 0 s
    _root_.guard (n < 4294967295 && Key.index n == .str s)
    some n

end Key

-- Property lists are in creation order. Overwriting preserves position.
-- An index must have a canonical spelling and cannot be 2^32 - 1.
def orderKeys (keys : List Key) : List Key :=
  let indices := keys.filterMap fun k => k.arrayIndex.map (fun i => (i, k))
  let strings := keys.filter fun k => match k with
    | .str _ => k.arrayIndex.isNone
    | .sym _ => false
  let symbols := keys.filter fun k => match k with
    | .str _ => false
    | .sym _ => true
  ((indices.mergeSort (fun a b => a.1 ≤ b.1)).map Prod.snd) ++ strings ++ symbols

def Obj.ownKeys (o : Obj) := orderKeys ((o.props.map Prod.fst).eraseDups)

def update (k : Key) (d : Descriptor) : List (Key × Descriptor) → List (Key × Descriptor)
  | [] => [(k,d)]
  | (x,v) :: tail => if k = x then (k,d) :: tail else (x,v) :: update k d tail

def Obj.define (o : Obj) (k : Key) (d : Descriptor) : Obj :=
  { o with props := update k d o.props }

def Obj.remove (o : Obj) (k : Key) : Obj :=
  { o with props := o.props.filter fun p => p.1 != k }

-- Deletion only inspects the current object's own descriptor (§10.1.10).
def ordinaryDelete (target : Ref) (k : Key) : Action Bool := do
  let s ← current
  let some d := (s target).own k | ret true
  if !d.configurable then return false
  commit target ((s target).remove k) (.delete target k)
  ret true

def ordinaryGet (hooks : Hooks) : Nat → Ref → Key → Val → Action Val
  | 0, _, _, _ => unsupported
  | n + 1, target, k, receiver => do
    let s ← current
    match (s target).own k with
    | none =>
      match (s target).proto with
      | none => ret .undef
      | some parent => ordinaryGet hooks n parent k receiver
    | some d =>
      match d.kind with
      | .data value _ => ret value
      | .accessor none _ => ret .undef
      | .accessor (some getter) _ => call hooks getter receiver []

def dataDescriptor (o : Obj) (k : Key) (v : Val) : Option Descriptor :=
  match o.own k with
  | some d =>
    match d.kind with
    | .data _ true => some { d with kind := .data v true }
    | _ => none
  | none => if o.extensible then some { kind := .data v true } else none

def writeData (receiver : Val) (k : Key) (v : Val) : Action Bool := do
  let .ref x := receiver | ret false
  let s ← current
  let o := s x
  let some desc := dataDescriptor o k v | ret false
  commit x (o.define k desc) (.define x k v)
  ret true

def ordinarySet (hooks : Hooks) : Nat → Ref → Key → Val → Val → Action Bool
  | 0, _, _, _, _ => unsupported
  | n + 1, target, k, v, receiver => do
    let s ← current
    match (s target).own k with
    | none =>
      match (s target).proto with
      | none => writeData receiver k v
      | some parent => ordinarySet hooks n parent k v receiver
    | some d =>
      match d.kind with
      | .data _ false => ret false
      | .data _ true => writeData receiver k v
      | .accessor _ none => ret false
      | .accessor _ (some setter) =>
        let _ ← call hooks setter receiver [v]
        ret true

-- Strict Set promotes a negative internal-method result to TypeError.
def requireSet (result : Action Bool) : Action Unit := do
  if ← result then ret () else typeError

def safeParent (s : Heap) (target : Ref) : Nat → Option Ref → Option Bool
  | _, none => some true
  | 0, some _ => none
  | n + 1, some x =>
    if target = x then some false else safeParent s target n (s x).proto

def ordinarySetPrototypeOf (fuel : Nat) (x : Ref) (parent : Option Ref) : Action Bool := do
  let s ← current
  if (s x).proto = parent then return true
  if !(s x).extensible then return false
  let some safe := safeParent s x fuel parent | unsupported
  if !safe then return false
  commit x { s x with proto := parent } (.prototype x parent)
  return true

def objectSetPrototypeOf (fuel : Nat) (x : Ref) (parent : Option Ref) : Action Val := do
  requireSet (ordinarySetPrototypeOf fuel x parent)
  ret (.ref x)

end ECMA.Objects
