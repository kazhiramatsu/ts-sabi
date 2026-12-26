import ElementPattern
import CallableTypes
import LocalExports

namespace Source

structure Entry where
  head : Header
  paramTypes : List (List Item)
  result : List Item
  body : List Item
  exported : Bool

def signature : Coverage.Binding → List Item → Option (List Item × List Item)
  | .function, .group 40 args :: .punct 58 :: rest
  | .arrow, .punct 61 :: .group 40 args :: .punct 58 :: rest => some (args, rest)
  | _, _ => none

def predicateResult : List Item → Bool
  | .word _ :: next :: _ => next.named "is"
  | _ => false

def readParams (args : List Item) : Option (List (List Nat × List Item)) := do
  if args.isEmpty then return []
  let parts ← TypeDefinition.parameters args
  let parts := if parts.getLast?.any List.isEmpty then parts.dropLast else parts
  parts.mapM fun arg => do
    let .word name :: .punct 58 :: ty := arg | none
    guard (!ty.isEmpty)
    some (name, ty)

-- A following declaration can start without an explicit semicolon. The
-- identifier "type" can also be a parameter and keywords can be properties.
private def splitStatement (property : Bool) : List Item → List Item × List Item
  | [] => ([], [])
  | t :: ts =>
    let alias := match ts with
      | .word _ :: .punct 61 :: _ | .word _ :: .punct 60 :: _ => t.named "type"
      | _ => false
    if t.atCode 59 then ([], ts)
    else if !property && (t.named "export" || t.named "const" || t.named "function" ||
        t.named "interface" || alias)
      then ([], t :: ts)
    else
      let (front, rest) := splitStatement (t.atCode 46) ts
      (t :: front, rest)

def statement (property : Bool) (ts : List Item) : List Item :=
  (splitStatement property ts).1

def splitBody : Coverage.Binding → List Item → Option (List Item × List Item)
  | .function, ts => do
    -- The return type itself can contain record type literals.
    let some (.group 123 body) := ts.getLast? | none
    some (ts.dropLast, [.group 123 body])
  | .arrow, ts => do
    let (result, rest) := ts.span (fun t => match t with | .arrow => false | _ => true)
    let .arrow :: body := rest | none
    guard (!body.isEmpty)
    some (result, body)

private def entry (exported : Bool) (b : Coverage.Binding) (name : List Nat) (ts : List Item) :
    Option (Entry × List Item) := do
  let (args, rest) ← signature b ts
  let params ← readParams args
  let (content, remaining) := splitStatement false rest
  let (result, body) ← splitBody b content
  guard (!result.isEmpty)
  let h : Header := ⟨b, name, predicateResult result, params.map Prod.fst⟩
  some (⟨h, params.map Prod.snd, result, body, exported⟩, remaining)

-- Check the boundary of a type declaration even if the alias is unused.
-- A second statement after a semicolonless alias must not become part of
-- the type. The type reader checks the actual grouped fields and operands.
private def typeAtom : Item → Bool
  | .word _ | .quoted _ | .group 40 _ | .group 123 _ => true
  | _ => false

private def aliasTerms : List Item → Bool
  | [.group 91 (_ :: _)] => true
  | [.word modifier, t, .group 91 []] => modifier == letters "readonly" && typeAtom t
  | [t, .group 91 (_ :: _)] => typeAtom t
  | [.word op, t] => op == letters "keyof" && typeAtom t
  | [t] => typeAtom t
  | .punct 124 :: ts | .punct 38 :: ts => aliasTerms ts
  | t :: .punct 124 :: ts | t :: .punct 38 :: ts => typeAtom t && aliasTerms ts
  | _ => false

-- An interface body is one brace group. Inheritance over closed data
-- views uses the same intersections as type aliases. A malformed header
-- must never consume a following executable declaration.
private def interfaceType (items : List Item) : Option (List Item × List Item) := do
  let (parents, tail) := items.span fun t => match t with | .group 123 _ => false | _ => true
  let .group 123 fields :: rest := tail | none
  let names ← if parents.isEmpty then some [] else do
    let .word kw :: bases := parents | none
    guard (kw == letters "extends" && !bases.isEmpty)
    (bases.splitOnP (Item.atCode 44)).mapM fun part => do
      let [.word name] := part | none
      some (Item.word name)
  let atoms := if fields.isEmpty then names else names ++ [.group 123 fields]
  guard (!atoms.isEmpty)
  return (atoms.intersperse (.punct 38), rest)

abbrev ModuleParts := List Entry × TypeBindings

-- Consume the whole module, one declaration at a time. Merely searching
-- for keywords could skip an executable block or statement between two
-- otherwise supported functions.
private def collect : Nat → List Item → Option (List Entry × TypeBindings × LocalExports.Names)
  | _, [] => some ([], [], [])
  | 0, _ => none
  | fuel + 1, .punct 59 :: ts => collect fuel ts
  | fuel + 1, t :: ts => do
    if let some (names,rest) := LocalExports.clause (t :: ts) then
      let (es,types,listed) ← collect fuel rest
      return (es,types,names ++ listed)
    let body := if t.named "export" then ts else t :: ts
    let .word k :: .word name :: tail := body | none
    if k == letters "type" || k == letters "interface" then
      guard (name != letters "ReadonlyArray" && !TypeDefinition.utilityName name && !CallableType.builtin name)
      let (params, tail) ← TypeDefinition.header tail
      let (terms, rest) ← if k == letters "interface" then interfaceType tail else do
        let .punct 61 :: ty := tail | none
        let (terms, rest) := splitStatement false ty
        guard (aliasTerms terms || (ElementPattern.parse terms).isSome || (params.isEmpty &&
          ((CallableType.queryName terms).isSome || (CallableType.parse terms).isSome ||
            (CallableType.projection terms).isSome ||
            (TypeDefinition.applied terms).isSome || (TypeDefinition.utility terms).isSome ||
            (ElementPattern.application terms).isSome)))
        some (terms, rest)
      let (values, types, listed) ← collect fuel rest
      guard (!(types.any fun b => b.1 == name))
      return (values, (name, ⟨params, terms, none⟩) :: types, listed)
    let b ← keyword k
    let (decl, rest) ← entry (t.named "export") b name tail
    let (values, types, listed) ← collect fuel rest
    some (decl :: values, types, listed)

private def hasOptional : List Token → Bool
  | .punct 63 :: .punct 46 :: _ => true
  | _ :: ts => hasOptional ts
  | [] => false

def callableOf (es : List Entry) (name : List Nat) : Option CallableType := do
  let e ← es.find? fun e => e.head.name == name
  guard (!e.head.predicate && e.head.parameters.length == e.paramTypes.length)
  return ⟨false,e.paramTypes,e.result⟩

theorem callable_origin {es : List Entry} {name : List Nat} {t : CallableType}
    (ok : callableOf es name = some t) :
    ∃ e ∈ es, e.head.name = name ∧ t = ⟨false,e.paramTypes,e.result⟩ := by
  obtain ⟨e,find,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  exact ⟨e,List.mem_of_find?_eq_some find,beq_iff_eq.mp (show (e.head.name == name) = true from
    List.find?_some (p := fun x : Entry => x.head.name == name) find),rfl⟩

private def resolveCallable (es : List Entry) (d : TypeDefinition) : TypeDefinition := Id.run do
  if !d.params.isEmpty then return d
  if let some n := CallableType.queryName d.terms then
    return { d with callable := callableOf es n }
  if let some p := CallableType.projection d.terms then
    if p.query then
      if let some terms := (callableOf es p.name).bind p.select then return {d with terms}
  return {d with callable := CallableType.parse d.terms}

def moduleParts (text : List Nat) : Option ModuleParts := do
  let tokens ← programLex text
  -- The ordinary TS lexer drops trivia after '?'. Check adjacency
  -- separately so neither whitespace nor comments can manufacture '?.'.
  if hasOptional tokens then guard (Template.lex text).isSome
  let items ← group [] [] tokens
  let (es,types,listed) ← collect items.length items
  let es ← if listed.isEmpty then some es else do
    guard (LocalExports.valid (es.map fun e => (e.head.name,e.exported)) listed)
    some (es.map fun e => {e with exported := LocalExports.published e.exported listed e.head.name})
  return (es,types.map fun (name,d) => (name,resolveCallable es d))

def entries (text : List Nat) := (moduleParts text).map Prod.fst

def lookup (text : List Nat) (ds : List Coverage.Decl) (id : Nat) : Option Entry := do
  let d ← ds.find? (fun d => d.id == id)
  let parsed ← entries text
  parsed.find? (fun entry => decide (entry.head = header d))

theorem lookup_member {text : List Nat} {ds : List Coverage.Decl} {id : Nat} {entry : Entry}
    (h : lookup text ds id = some entry) :
    ∃ d ∈ ds, d.id = id ∧ entry.head = header d ∧ entry ∈ (entries text).getD [] := by
  obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨parsed, he, hi⟩ := Option.bind_eq_some_iff.mp h
  have did := List.find?_some hd
  have eq := List.find?_some hi
  exact ⟨d, List.mem_of_find?_eq_some hd, eq_of_beq did, of_decide_eq_true eq,
    by rw [he]; exact List.mem_of_find?_eq_some hi⟩

def bindings (text : List Nat) : Option (List Header) :=
  (entries text).map (List.map Entry.head)

def Reflects (text : List Nat) (ds : List Coverage.Decl) : Prop :=
  bindings text = some (ds.map header)

instance (text : List Nat) (ds : List Coverage.Decl) : Decidable (Reflects text ds) := by
  unfold Reflects
  infer_instance

theorem binding_covered {text : List Nat} {ds : List Coverage.Decl} {cs : List Coverage.Claim}
    (source : Reflects text ds) (valid : Coverage.Correct ds cs)
    (h : Header) (member : h ∈ (bindings text).getD []) :
    ∃ d ∈ ds, header d = h ∧
      ∃ c ∈ cs, d.id ∈ Coverage.slots c.task ∧ Coverage.Linked ds c.task ∧ c.law ∧
        ∀ other ∈ cs, d.id ∈ Coverage.slots other.task → other.task = c.task := by
  rw [source, Option.getD_some] at member
  obtain ⟨d, hd, eq⟩ := List.mem_map.mp member
  exact ⟨d, hd, eq, Coverage.each_declaration valid hd⟩

end Source
