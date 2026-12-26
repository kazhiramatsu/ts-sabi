import ScalarSequence
import RecordFlow
import RecordKeys
import Effects

/- Property initializers run in source order. Only the resulting values
   are looked up by key in the canonical order of the record schema.
   A literal discriminant contributes no computation. -/
namespace Source.Scalar
open Primitive Structural
variable {ρ α : Type}

def getField [Inhabited α] (project : Value → Term α) (s : Schema)
    (key : Key) (x : s.Payload) : Term α :=
  match s.object x key with
  | some v => project v
  | none => Term.fail .projection

theorem missing_property [Inhabited α] (project : Value → Term α) (s : Schema)
    (key : Key) (x : s.Payload) (absent : s.object x key = none) :
    (getField project s key x).execute = .error .projection := by
  rw [getField, absent]
  rfl

theorem field_value [Inhabited α] (project : Value → Term α) (s : Schema)
    (key : Key) (x : s.Payload) (v : Value) (found : s.object x key = some v) :
    getField project s key x = project v := by
  rw [getField, found]

-- A property whose declared types all use the same carrier needs
-- just one checked projection. Heterogeneous properties keep the full
-- value until the observations on this binding select its carrier.
def readField (s : Schema) (t : ρ → Term s.Payload) (key : Key)
    (candidates : List Shape) : Option (Typed ρ) := do
  let all ← fieldDomain s.rows key
  match all.tags with
  | [.str] => some (.str fun p => Term.bind (t p) (getField Term.asText s key))
  | [.bool] => some (.bool fun p => Term.bind (t p) (getField Term.asBool s key))
  | [.big] => some (.big fun p => Term.bind (t p) (getField Term.asBig s key))
  | [.num] => some (.num fun p => Term.bind (t p) (getField Term.asNumber s key))
  | _ =>
    let observed := (fieldDomain candidates key).getD all
    let value := fun p => Term.bind (t p) (getField Term.ret s key)
    if observed == all then return .union all value
    return Typed.fromValue observed (fun p => Term.restrictValue observed.tags (value p))

theorem field_read_exact (s : Schema) (v : s.Payload) (k : Key) (x : Value) :
    (getField Term.ret s k v).execute = .ok x ↔ s.object v k = some x := by
  rw [getField]
  cases s.object v k <;> simp [Term.execute_ret, Term.execute_fail]

theorem field_read_tag {s : Schema} {v : s.Payload} {k : Key} {x : Value}
    {rows : List Shape} {d : Domain} (nd : s.distinct = true) (mem : s.active v ∈ rows)
    (ok : fieldDomain rows k = some d) (read : (getField Term.ret s k v).execute = .ok x) :
    x.tag ∈ d.tags :=
  (field_domain_iff ok _).mpr ⟨_, mem, Schema.property_tag nd ((field_read_exact ..).mp read)⟩

/-- Computed property access evaluates the receiver before the key. Only
    ordinary, stable data properties are modeled in the scalar reader. -/
def atKey (s : Schema) (v : s.Payload) (k : Key) : Term Value :=
  getField Term.ret s k v

def indexValue (s : Schema) (v : Term s.Payload) (k : Term Key) : Term Value :=
  Term.bind v fun row => Term.bind k (atKey s row)

def readIndex (s : Schema) (v : ρ → Term s.Payload) (k : ρ → Term Key) :
    Option (Typed ρ) := do
  let keys ← s.keys
  let domain ← s.indexedDomain keys
  return Typed.fromValue domain (fun p => indexValue s (v p) (k p))

theorem index_order (s : Schema) (v : Term s.Payload) (k : Term Key) :
    (indexValue s v k).execute = v.execute.bind (fun row =>
      k.execute.bind (fun key => (atKey s row key).execute)) := by
  simp only [indexValue,Term.execute_bind]

theorem index_exact {s : Schema} {v : Term s.Payload} {k : Term Key}
    {row : s.Payload} {key : Key} (receiver : v.execute = .ok row)
    (argument : k.execute = .ok key) (x : Value) :
    (indexValue s v k).execute = .ok x ↔ s.object row key = some x := by
  rw [index_order,receiver,argument]
  exact field_read_exact ..

theorem index_total {s : Schema} {v : Term s.Payload} {k : Term Key}
    {row : s.Payload} {key : Key} {keys : Labels} {domain : Domain}
    (nd : s.distinct = true) (common : s.keys = some keys)
    (tags : s.indexedDomain keys = some domain)
    (receiver : v.execute = .ok row) (valid : s.Valid row)
    (argument : k.execute = .ok key) (member : key ∈ keys.values) :
    ∃ x, (indexValue s v k).execute = .ok x ∧ x.tag ∈ domain.tags := by
  obtain ⟨x,found⟩ := (Schema.keys_iff nd common key).mp member row valid
  exact ⟨x,(index_exact receiver argument x).mpr found,
    (Schema.indexedDomain_iff nd tags x.tag).mpr
      ⟨key,member,row,valid,(s.view_keys row).1,x,found,rfl⟩⟩

structure Initializer (ρ : Type) where
  key : Key
  syntaxValue : Expr
  value : Typed ρ

def matchingField (row : Shape) (p : Initializer ρ) : Bool :=
  match row.lookup p.key with
  | some (.label x) => p.syntaxValue == .str x
  | some (.flag x) => p.syntaxValue == .bool x
  | some f =>
    match p.value.kind with
    | .str => f.tag == .str
    | .num => f.tag == .num
    | .big => f.tag == .big
    | .bool => f.tag == .bool
    | .union d => d.tags.contains f.tag
    | _ => false
  | none => false

def prepareField (row : Shape) (p : Initializer ρ) : Option (Option (Key × Typed ρ)) := do
  let field ← row.lookup p.key
  let kind ← match field with
    | .label _ | .flag _ => return none
    | .text => some Kind.str
    | .boolean => some .bool
    | .big => some .big
    | .number => some .num
  some (some (p.key, ← p.value.returned kind))

def store (o : Object) (key : Key) (v : Value) : Object :=
  fun k => if k = key then some v else o k

def buildFields [Inhabited α] (finish : Object → Term α) (p : ρ) (o : Object) :
    List (Key × Typed ρ) → Term α
  | [] => finish o
  | (k, .big t) :: rest =>
    Term.bind (t p) fun x => buildFields finish p (store o k (.big x)) rest
  | (k, .bool t) :: rest =>
    Term.bind (t p) fun x => buildFields finish p (store o k (.bool x)) rest
  | (k, .num t) :: rest =>
    Term.bind (t p) fun x => buildFields finish p (store o k (.num x)) rest
  | (k, .str t) :: rest =>
    Term.bind (t p) fun x => buildFields finish p (store o k (.str x)) rest
  | _ => Term.fail .projection

theorem store_other (o : Object) (k name : Key) (v : Value) (h : name ≠ k) :
    store o k v name = o name := by simp [store, h]

theorem initializer_fault [Inhabited α] (finish : Object → Term α) (p : ρ)
    (o : Object) (k : Key) (v : Typed ρ) (rest : List (Key × Typed ρ)) (fault : Fault)
    (simple : ∃ e, v.kind.element = some e ∧ e.ops.isSome)
    (fails : v.observe p = .error fault) :
    (buildFields finish p o ((k,v) :: rest)).execute = .error fault := by
  cases v <;> simp [Typed.kind, Kind.element, Element.ops] at simple
  all_goals
    rw [buildFields, Term.execute_bind]
    rename_i t
    simp only [Typed.observe] at fails
    cases h : (t p).execute <;> simp_all [Except.bind, Except.map]

def construct (s : Schema) (fields : List (Initializer ρ)) : Option (Typed ρ) := do
  guard (fields.map Initializer.key).Nodup
  guard (!fields.any fun f => f.key == fieldKey (letters "__proto__"))
  let matchesRow := fun (row : Shape) =>
    row.length == fields.length && fields.all (matchingField row)
  guard (s.rows.countP matchesRow == 1)
  let index := s.rows.findIdx matchesRow
  let row ← s.rows[index]?
  let values ← fields.mapM (prepareField row)
  let finish := fun o => match s.construct index o with
    | some v => Term.ret v
    | none => Term.fail .projection
  some (.record s fun p => buildFields finish p (fun _ => none) values.reduceOption)

def conditional (target : Option Kind) (test yes no : Typed ρ) : Option (Typed ρ) := do
  if let some (.record s) := target then
    return ← test.branch (← yes.returned (.record s)) (← no.returned (.record s))
  test.branch yes no

end Source.Scalar
