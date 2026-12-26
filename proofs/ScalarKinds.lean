import MappedKeys

namespace Source.Scalar

def Element.encode : Element → List Nat
  | .bool => [0]
  | .big => [1]
  | .str => [2]
  | .num => [3]
  | .record s => 4 :: s.encode

def Element.decode : List Nat → Option Element
  | [0] => some .bool
  | [1] => some .big
  | [2] => some .str
  | [3] => some .num
  | 4 :: cs => (Schema.decode cs).map .record
  | _ => none

theorem Element.decode_encode (e : Element) : decode e.encode = some e := by
  cases e <;> try rfl
  simp [encode, decode, Schema.decode_encode]

inductive Kind where
  | bool | big | str | num
  | union (domain : Domain)
  | array (element : Element)
  | labels (domain : Labels)
  | record (schema : Schema)
  deriving DecidableEq

def Kind.encode : Kind → List Nat
  | .bool => [0]
  | .big => [1]
  | .str => [2]
  | .num => [3]
  | .union d => 4 :: d.encode
  | .array e => 5 :: e.encode
  | .labels d => 6 :: d.encode
  | .record s => 7 :: s.encode

def Kind.decode : List Nat → Option Kind
  | [0] => some .bool
  | [1] => some .big
  | [2] => some .str
  | [3] => some .num
  | 4 :: rest => (Domain.decode rest).map .union
  | 5 :: cs => (Element.decode cs).map .array
  | 6 :: cs => (Labels.decode cs).map .labels
  | 7 :: cs => (Schema.decode cs).map .record
  | _ => none

theorem Kind.decode_encode (k : Kind) : decode k.encode = some k := by
  cases k <;> try rfl
  · simp [encode, decode, Domain.decode_encode]
  · simp [encode, decode, Element.decode_encode]
  · simp [encode, decode, Labels.decode_encode]
  · simp [encode, decode, Schema.decode_encode]

def Kind.runtime : Kind → Kind
  | .labels _ => .str
  | k => k

def Kind.element : Kind → Option Element
  | .bool => some .bool
  | .big => some .big
  | .num => some .num
  | .str => some .str
  | .record s => some (.record s)
  | _ => none

def Element.kind : Element → Kind
  | .bool => .bool
  | .big => .big
  | .num => .num
  | .str => .str
  | .record s => .record s

theorem Element.of_kind (e : Element) : e.kind.element = some e := by cases e <;> rfl

abbrev Aliases := TypeBindings

def aliases (text : List Nat) : Option Aliases := (moduleParts text).map Prod.snd

open Structural in
private def indexedRecord (s : Schema) (d : Labels) : Option Kind := do
  guard (d.values.all (Schema.allPresent s.rows))
  let fields := s.selections d
  if fields.all (fun f => match f with | .label _ => true | _ => false) then
    return .labels (← s.indexedLabels d)
  -- Preserve string literals exactly. A mixed literal and primitive
  -- domain or a single boolean literal requires a richer value type.
  guard (fields.all fun f => match f with | .flag _ | .label _ => false | _ => true)
  let domain ← s.indexedDomain d
  match domain.tags with
  | [.str] => return .str
  | [.num] => return .num
  | [.big] => return .big
  | [.bool] => return .bool
  | _ => return .union domain

private def dataField : Kind → Option Structural.Field
  | .bool => some .boolean
  | .str => some .text
  | .big => some .big
  | .num => some .number
  | _ => none

private def readMapped (read : List Item → Option Kind) (m : MappedKeys) : Option Kind := do
  let .labels keys ← read m.keys | none
  if let [.word base,.group 91 [.word k]] := m.value then
    guard (k == m.binder && base != m.binder)
    let .record (.last row) ← read [.word base] | none
    return .record (← MappedKeys.schema keys (fun k => row.lookup k))
  guard (!m.value.any fun t => match t with | .word n => n == m.binder | _ => false)
  let field ← dataField (← read m.value)
  return .record (← MappedKeys.schema keys (fun _ => some field))

private def utility (read : List Item → Option Kind) (name : List Nat)
    (args : List (List Item)) : Option Kind := do
  if name == letters "Readonly" || name == letters "Required" then
    let [t] := args | none
    let .record r ← read t | none
    return .record r
  let [x,y] := args | none
  if name == letters "Record" then
    let .labels keys ← read x | none
    let field ← dataField (← read y)
    return .record (← MappedKeys.schema keys (fun _ => some field))
  let .record (.last row) ← read x | none
  let .labels keys ← read y | none
  let selected ← if name == letters "Pick" then some keys else do
    guard (name == letters "Omit")
    let domain ← (Schema.last row).keys
    Labels.ofList (domain.values.filter (fun k => !keys.values.contains k))
  return .record (← MappedKeys.schema selected (fun k => row.lookup k))

def readKind (types : Aliases) : Nat → List Item → Option Kind
  | 0, _ => none
  | fuel + 1, [.group 40 inner] => readKind types fuel inner
  | fuel + 1, ts => do
    if let .word op :: items := ts then
      if op == letters "keyof" then
        let .record schema ← readKind types fuel items | none
        return .labels (← schema.keys)
      if op == letters "readonly" then
        let some (.group 91 []) := items.getLast? | none
        let elem ← readKind types fuel items.dropLast
        return .array (← elem.element)
    if let some (.group 91 index) := ts.getLast? then
      let base ← readKind types fuel ts.dropLast
      let key ← readKind types fuel index
      match base, key with
      | .array e, .num => return e.kind
      | .record s, .labels keys => return ← indexedRecord s keys
      | _, _ => none
    if let [.group 123 members] := ts then
      if let some m := MappedKeys.parse members then
        return ← readMapped (readKind types fuel) m
    if let some (name,args) := TypeDefinition.utility ts then
      return ← utility (readKind types fuel) name args
    if let some (name, args) := TypeDefinition.applied ts then
      if let some (_, d) := types.find? (fun p => p.1 == name) then
        return ← readKind types fuel (← d.instantiate args)
      let [arg] := args | none
      guard (name == letters "ReadonlyArray")
      return .array (← (← readKind types fuel [.word arg]).element)
    if let [.word w] := ts then
      if w == letters "bigint" then return .big
      if w == letters "boolean" then return .bool
      if w == letters "number" then return .num
      if w == letters "string" then return .str
      if let some (_, ty) := types.find? (fun p => p.1 == w) then
        return ← readKind types fuel (← ty.instantiate [])
    let resolve := fun name => (types.find? (fun p => p.1 == name)).bind fun d => d.2.instantiate []
    if let some s := readSchema resolve (fuel+1) ts then return .record s
    if let some d := readLabels fuel ts then return .labels d
    let t ← readType fuel ts
    return .union (← Domain.ofType t)

end Source.Scalar
