import VarianceWitness
import TypeApplication

/- Source-only certificates for nonrecursive declarations. At least one
   parameter per declaration carries an explicit variance contract.
   Unannotated parameters are held fixed. Names are ASCII identifiers.
   Generic applications, constructors, index signatures, optional
   parameters and overloads are outside the fragment. Semicolons or
   commas separate adjacent record fields. -/
namespace Source.Variance

structure File where
  declarations : List Declaration
  deriving DecidableEq

def File.names (f : File) := f.declarations.map Declaration.name
def File.verdicts (f : File) := f.declarations.map Declaration.failure

namespace Reader

private def identifier (w : Ident) : Bool :=
  !w.isEmpty && !numberHead w && w.all (fun n => n < 128 && wordUnit n)

private def atom (w : Ident) : Bool :=
  ["string","number","bigint","boolean","symbol","undefined","null","never","void"].any
    fun name => w == letters name

private def binding (w : Ident) : Bool :=
  identifier w && !atom w && !["in","out","readonly","any","unknown","this","new",
    "extends","static","class","function","type","interface","object","infer","keyof",
    "unique","export","declare","default","true","false","arguments","eval"].any
    (fun name => w == letters name)

private def parameter : List Item → Option Param
  | [.word name] => do
    _root_.guard (binding name)
    return ⟨name,.unannotated⟩
  | [.word kw,.word name] => do
    _root_.guard (binding name)
    if kw == letters "out" then return ⟨name,.covariant⟩
    _root_.guard (kw == letters "in")
    return ⟨name,.contravariant⟩
  | [.word kw,.word second,.word name] => do
    _root_.guard (kw == letters "in" && second == letters "out" && binding name)
    return ⟨name,.invariant⟩
  | _ => none

private def parameters (raw : List Item) : Option (List Param × List Item) := do
  let .punct 60 :: tail := raw | none
  let (args,.punct 62 :: rest) := tail.span (fun t => !t.atCode 62) | none
  let params ← (← TypeDefinition.parameters args).mapM parameter
  _root_.guard (params.any (fun p => p.annotation != .unannotated) &&
    decide (params.map Param.name).Nodup)
  return (params,rest)

private def separator (t : Item) := t.atCode 59 || t.atCode 44

private inductive Member where
  | property (readOnly : Bool)
  | method (args : List Item)

private def field (raw : List Item) : Option (Ident × Member × List Item) := do
  match raw with
  | .word k :: .punct 58 :: ty =>
    _root_.guard (identifier k)
    return (k,.property false,ty)
  | .word ro :: .word k :: .punct 58 :: ty =>
    _root_.guard (ro == letters "readonly" && identifier k)
    return (k,.property true,ty)
  | .word k :: .group 40 args :: .punct 58 :: ty =>
    _root_.guard (identifier k && k != letters "new" && k != letters "constructor")
    return (k,.method args,ty)
  | _ => none

private def fields (items : List Item) : Option (List (Ident × Member × List Item)) := do
  if items.isEmpty then return []
  let raw := if items.getLast?.any separator then items.dropLast else items
  let fs ← (raw.splitOnP separator).mapM field
  _root_.guard (decide (fs.map Prod.fst).Nodup)
  return fs

private def arguments (items : List Item) : Option (List (List Item)) := do
  if items.isEmpty then return []
  let xs ← (← TypeDefinition.parameters items).mapM fun x => do
    let .word name :: .punct 58 :: ty := x | none
    _root_.guard (identifier name && name != letters "this")
    return (name,ty)
  _root_.guard (decide (xs.map Prod.fst).Nodup)
  return xs.map Prod.snd

-- Methods admit direct, comparable argument types in either direction.
-- Only atomic arguments are lowered this way. A record would require
-- choosing one shared direction for all of its components.
private def flexible : Term Param → Option (Term Param)
  | .slot p => some (.flexible p)
  | .fixed n => some (.fixed n)
  | _ => none

-- For a callback passed directly to a method, TypeScript compares the
-- callback parameters covariantly relative to the method. Its return
-- is checked in either direction. The normal arrow reversal already
-- supplies the first rule after reversing the method argument.
private def methodArgument : Term Param → Option (Term Param)
  | .arrow params result => do return .arrow params (← flexible result)
  | arg => flexible arg

def term (ps : List Param) : Nat → List Item → Option (Term Param)
  | 0, _ => none
  | _, [.word name] => do
    if let some p := ps.find? (fun p => p.name == name) then return .slot p
    _root_.guard (atom name)
    return .fixed name
  | fuel+1, [.group 40 inner] => term ps fuel inner
  | fuel+1, [.group 123 body] => do
    let fs ← (← fields body).mapM fun (name,kind,items) => do
      let result ← term ps fuel items
      match kind with
      | .property ro => return Term.property name ro result
      | .method args =>
        let inputs ← (← arguments args).mapM (term ps fuel)
        let types ← inputs.mapM methodArgument
        return Term.method name (types.foldr Term.argument .empty) result
    return .record (fs.foldr (fun build rest => build rest) .empty)
  | fuel+1, .group 40 args :: .arrow :: result => do
    let types ← (← arguments args).mapM (term ps fuel)
    return .arrow (types.foldr Term.argument .empty) (← term ps fuel result)
  | _, _ => none

private def one (fuel : Nat) (raw : List Item) : Option (Declaration × List Item) := do
  let items := if raw.head?.any (Item.named "export") then raw.tail else raw
  let .word kw :: .word name :: tail := items | none
  _root_.guard (binding name)
  let (ps,body) ← parameters tail
  let (ty,rest) ← if kw == letters "interface" then do
      let .group 123 members :: suffix := body | none
      let rest := if suffix.head?.any (Item.atCode 59) then suffix.tail else suffix
      pure ([Item.group 123 members],rest)
    else do
      _root_.guard (kw == letters "type")
      let .punct 61 :: rhs := body | none
      let (ts,rest) := rhs.span (fun t => !t.atCode 59)
      pure (ts,rest.tail)
  let parsed ← term ps fuel ty
  match parsed with
  | .record _ | .arrow .. => return (⟨name,ps,parsed⟩,rest)
  | _ => none

private def declarations (fuel : Nat) : Nat → List Item → Option (List Declaration)
  | _, [] => some []
  | 0, _ => none
  | n+1, items => do
    let (d,rest) ← one fuel items
    return d :: (← declarations fuel n rest)

def decode (text : List Nat) : Option File := do
  let ts ← lex text
  let items ← group [] [] ts
  return ⟨← declarations (text.length+1) (items.length+1) items⟩

end Reader

def File.valid (f : File) :=
  !f.declarations.isEmpty && decide f.names.Nodup && f.declarations.all Declaration.scoped

def Corresponds (text : List Nat) (f : File) : Prop :=
  Reader.decode text = some f ∧ f.valid = true

def read (text : List Nat) : Option File := do
  let f ← Reader.decode text
  if f.valid then some f else none

variable {text : List Nat} {f : File}

theorem read_iff : read text = some f ↔ Corresponds text f := by
  constructor
  · intro h
    obtain ⟨src,parsed,ok⟩ := Option.bind_eq_some_iff.mp h
    split at ok
    · cases ok
      exact ⟨parsed,by assumption⟩
    contradiction
  · rintro ⟨parsed,valid⟩
    simp [read,parsed,valid]

theorem Corresponds.coverage (h : Corresponds text f) :
    f.names.Nodup ∧ f.names ≠ [] ∧ f.names.length = f.verdicts.length := by
  have valid := h.2
  simp [File.valid] at valid
  exact ⟨valid.1.2,by simpa [File.names] using valid.1.1,by simp [File.names,File.verdicts]⟩

theorem Corresponds.scoped (h : Corresponds text f) {d : Declaration}
    (mem : d ∈ f.declarations) : d.scoped = true := by
  have valid := h.2
  simp only [File.valid,Bool.and_eq_true] at valid
  exact List.all_eq_true.mp valid.2 _ mem

end Source.Variance
