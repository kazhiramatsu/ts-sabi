import TotalSpecification
import SourceTemplate

/- Read the text emitted by the compiler. An ES module contains only
   functions, const arrows and local export lists. The type
   environment comes from TypeScript. The executable bodies *all* come
   from the JavaScript text, including those of guards and contracts. -/
namespace Source.JavaScript
open Primitive Coverage Scalar

structure Binding where
  exported : Bool
  form : Coverage.Binding
  name : List Nat
  parameters : List (List Nat)
  deriving DecidableEq

structure Definition where
  binding : Binding
  body : List Item

private def parameters : List Item → Option (List (List Nat))
  | [] => some []
  | .word name :: [] | .word name :: .punct 44 :: [] => some [name]
  | .word name :: .punct 44 :: more => (parameters more).map (name :: ·)
  | _ => none

-- TypeScript's printer emits a semicolon even for an expression body.
-- Requiring it prevents an unrecognised top-level statement being skipped.
private def arrow : List Item → Option (List (List Nat) × List Item × List Item)
  | .punct 61 :: args :: .arrow :: items => do
    let names ← match args with
      | .group 40 raw => parameters raw
      | .word name => some [name]
      | _ => none
    let (body, rest) := items.span (fun x => !x.atCode 59)
    let .punct 59 :: tail := rest | none
    guard (!body.isEmpty)
    some (names, body, tail)
  | _ => none

private def collect : Nat → List Item → Option (List Definition × LocalExports.Names)
  | _, [] => some ([],[])
  | 0, _ => none
  | fuel + 1, .punct 59 :: ts => collect fuel ts
  | fuel + 1, t :: ts => do
    if let some (names,tail) := LocalExports.clause (t :: ts) then
      let (decls,listed) ← collect fuel tail
      return (decls,names ++ listed)
    let exported := t.named "export"
    let .word k :: .word name :: rest := if exported then ts else t :: ts | none
    let form ← keyword k
    let (names, body, tail) ← match form with
      | .function => do
        let .group 40 args :: .group 123 inner :: tail := rest | none
        some (← parameters args, [.group 123 inner], tail)
      | .arrow => arrow rest
    let decl : Definition := ⟨⟨exported, form, name, names⟩, body⟩
    let (decls,listed) ← collect fuel tail
    some (decl :: decls,listed)

def definitions (js : List Nat) : Option (List Definition) := do
  let items ← group [] [] (← Template.lex js)
  let (decls,listed) ← collect items.length items
  if listed.isEmpty then return decls
  guard (LocalExports.valid (decls.map fun d => (d.binding.name,d.binding.exported)) listed)
  return decls.map fun d => { d with binding := { d.binding with
    exported := LocalExports.published d.binding.exported listed d.binding.name } }

def expected (e : Entry) : Binding :=
  ⟨e.exported, e.head.binding, e.head.name, e.head.parameters⟩

def bindings (js : List Nat) : Option (List Binding) :=
  (definitions js).map (List.map Definition.binding)

def expectedBindings (ts : List Nat) : Option (List Binding) :=
  (entries ts).map (List.map expected)

-- The type signature is ghost data. In particular, neither this structure
-- nor the alias environment contains an implementation or contract body.
-- Collect local const and let declarations in traversal order. Keep the name
-- even for an unannotated declaration, so identical names in distinct
-- branches cannot accidentally exchange their types.
private abbrev Locals := List (List Nat × List Item)

private def localTypes : Nat → List Item → Locals
  | 0, _ | _, [] => []
  | fuel + 1, .group 123 inner :: rest =>
    localTypes fuel inner ++ localTypes fuel rest
  | fuel + 1, .punct 46 :: .word _ :: rest => localTypes fuel rest
  | fuel + 1, .word kw :: .word n :: rest =>
    if kw == letters "const" || kw == letters "let" then
      let (ty, tail) := rest.span (fun t => !t.atCode 61)
      (n, ty) :: localTypes fuel tail
    else localTypes fuel (.word n :: rest)
  | fuel + 1, _ :: rest => localTypes fuel rest

-- Only insert a checked type between an emitted const name and its
-- emitted equals sign. All right hand sides and their order come from JS.
private def restore (types : Aliases) (limit : Nat) :
    Nat → List Item → Locals → Option (List Item × Locals)
  | _, [], locals => some ([], locals)
  | 0, _, _ => none
  | fuel + 1, .group 123 inner :: rest, locals => do
    let (body, left) ← restore types limit fuel inner locals
    let (tail, more) ← restore types limit fuel rest left
    some (.group 123 body :: tail, more)
  | fuel + 1, .punct 46 :: .word field :: rest, locals => do
    let (tail, more) ← restore types limit fuel rest locals
    some (.punct 46 :: .word field :: tail, more)
  | fuel + 1, .word kw :: .word n :: rest, locals => do
    if kw == letters "const" || kw == letters "let" then
      let .punct 61 :: init := rest | none
      let (name, ty) :: left := locals | none
      guard (name == n)
      if !ty.isEmpty then
        let .punct 58 :: raw := ty | none
        guard ((readKind types limit raw).isSome)
      let (tail, more) ← restore types limit fuel init left
      return (.word kw :: .word n :: (ty ++ .punct 61 :: tail), more)
    let (tail, more) ← restore types limit fuel (.word n :: rest) locals
    some (.word kw :: tail, more)
  | fuel + 1, t :: rest, locals => do
    let (tail, more) ← restore types limit fuel rest locals
    some (t :: tail, more)

structure Signature where
  predicate : Bool
  paramTypes : List (List Item)
  result : List Item
  locals : List (List Nat × List Item)

def signature (fuel : Nat) (e : Entry) : Signature :=
  ⟨e.head.predicate, e.paramTypes, e.result, localTypes fuel e.body⟩

def annotate (types : Aliases) (limit : Nat) (d : Definition) (s : Signature) :
    Option Entry := do
  let (body, []) ← restore types limit limit d.body s.locals | none
  some ⟨⟨d.binding.form, d.binding.name, s.predicate, d.binding.parameters⟩,
    s.paramTypes, s.result, body, d.binding.exported⟩

def library (ts js : List Nat) (ds : List Decl) : Option Library := do
  let (source, types) ← moduleParts ts
  let signatures := source.map (signature ts.length)
  let code ← definitions js
  guard (code.length = signatures.length)
  let limit := ts.length + js.length
  let es ← (code.zip signatures).mapM fun (d, s) => annotate types limit d s
  guard (es.map Entry.head = ds.map header)
  let globalUndefined := !(ds.any fun d => d.name == letters "undefined")
  some (es.map fun e => (readFunction types limit e false, readPredicate limit globalUndefined e))

def invoke (ts js : List Nat) (ds : List Decl) (id : Nat)
    (args : List Datum) : Option (Except Fault Datum) := do
  let fs ← library ts js ds
  let f ← functionAt fs ds id
  let d ← ds.find? (fun d => d.id == id)
  let term ← f.build fs ds d.name args
  some (term.observe ())

def guardIds (ds : List Decl) : List Nat :=
  (tasks ds).filterMap fun t => match t with | .guard i => some i | _ => none

def guardAtId (ts js : List Nat) (ds : List Decl) (id : Nat) : Option Predicate := do
  let fs ← library ts js ds
  let slot ← fs[ds.findIdx (fun d => d.id == id)]?
  slot.2

def signatureOf (ts js : List Nat) (ds : List Decl) (id : Nat) :
    Option (List Kind × Kind) := do
  let fs ← library ts js ds
  let f ← functionAt fs ds id
  some (f.params.map Prod.snd, f.result)

-- Both parsers must succeed. A pair of missing or unreadable slots
-- cannot serve as evidence for corresponding function bodies.
structure Agrees (ts js : List Nat) (ds : List Decl) : Prop where
  read : declarationsOf ts = some ds
  surface : bindings js = expectedBindings ts
  shared : ∃ fs, Scalar.library ts ds = some fs ∧ library ts js ds = some fs ∧
    ∀ slot ∈ fs, slot.1.isSome ∨ slot.2.isSome
  guards : ∀ id ∈ guardIds ds, guardAtId ts js ds id = predicate ts ds id

variable {ts js : List Nat} {ds : List Decl} {i j : Nat}

theorem Agrees.library_eq (a : Agrees ts js ds) : library ts js ds = Scalar.library ts ds := by
  obtain ⟨_, h, eq, _⟩ := a.shared
  exact eq.trans h.symm

theorem Agrees.signature_eq (a : Agrees ts js ds) (id : Nat) :
    signatureOf ts js ds id = Scalar.signatureOf ts ds id := by
  unfold signatureOf Scalar.signatureOf Scalar.read
  rw [a.library_eq]
  cases Scalar.library ts ds with
  | none => rfl
  | some fs =>
    change (functionAt fs ds id).bind _ = (functionAt fs ds id).map _
    cases functionAt fs ds id <;> rfl

theorem Agrees.invoke_eq (a : Agrees ts js ds) (id : Nat) (args : List Datum) :
    invoke ts js ds id args = Scalar.invoke ts ds id args := by
  unfold invoke Scalar.invoke
  rw [a.library_eq]

theorem Agrees.guard_eq (a : Agrees ts js ds) (member : Task.guard i ∈ tasks ds) :
    guardAtId ts js ds i = predicate ts ds i :=
  a.guards i (List.mem_filterMap.mpr ⟨_, member, rfl⟩)

def judge (ts js : List Nat) (ds : List Decl) (i j : Nat) (args : List Datum) :
    Option Verdict :=
  match invoke ts js ds i args with
  | none => none
  | some (.error f) => some (.implementation f)
  | some (.ok v) =>
    match invoke ts js ds j (args ++ [v]) with
    | some (.error f) => some (.contract f)
    | some (.ok (.bool b)) => some (if b then .accepted else .rejected)
    | _ => none

theorem Agrees.judge_eq (a : Agrees ts js ds) (i j : Nat) (args : List Datum) :
    judge ts js ds i j args = Scalar.judge ts ds i j args := by
  simp only [judge, Scalar.judge, a.invoke_eq] <;> rfl

def Law (ts js : List Nat) (ds : List Decl) : Task → Prop
  | .guard id => ∃ p, guardAtId ts js ds id = some p ∧ ValidGuard p
  | .pair body post => ∃ params result,
      signatureOf ts js ds body = some (params, result) ∧
      signatureOf ts js ds post = some (params ++ [result], .bool) ∧
      ∀ args, Inputs params args → judge ts js ds body post args = some .accepted

def ProgramCorrect (ts js : List Nat) (ds : List Decl) : Prop :=
  bindings js = expectedBindings ts ∧ Covered ds (tasks ds) ∧
    ∀ t ∈ tasks ds, Law ts js ds t

theorem Agrees.law_iff (a : Agrees ts js ds) {t : Task} (member : t ∈ tasks ds) :
    Law ts js ds t ↔ Source.Law ts ds t := by
  cases t with
  | guard id => simp only [Law, Source.Law, GuardCorrect, a.guard_eq member]
  | pair i j => simp only [Law, Source.Law, CorrectPair, a.signature_eq, a.judge_eq]

theorem Agrees.correct_iff (a : Agrees ts js ds) :
    ProgramCorrect ts js ds ↔ Source.ProgramCorrect ts := by
  constructor
  · rintro ⟨_, cover, laws⟩
    exact ⟨_, a.read, cover, fun t mem => (a.law_iff mem).mp (laws t mem)⟩
  · rintro ⟨_, read, cover, laws⟩
    rw [a.read] at read
    cases read
    exact ⟨a.surface, cover, fun t mem => (a.law_iff mem).mpr (laws t mem)⟩

-- The emitted function returns a value in the declared domain and the
-- emitted postcondition accepts that value on the original arguments.
def Returns (ts js : List Nat) (ds : List Decl) (i j : Nat)
    (args : List Datum) (v : Datum) : Prop :=
  invoke ts js ds i args = some (.ok v) ∧
    invoke ts js ds j (args ++ [v]) = some (.ok (.bool true))

theorem Agrees.returns_iff (a : Agrees ts js ds) (args : List Datum) (v : Datum) :
    Returns ts js ds i j args v ↔ Scalar.Returns ts ds i j args v := by
  simp only [Returns, Scalar.Returns, a.invoke_eq]

def TypedProgram (ts js : List Nat) (ds : List Decl) : Prop :=
  ProgramCorrect ts js ds ∧ ∀ i j, Task.pair i j ∈ tasks ds →
    ∃ ps k, signatureOf ts js ds i = some (ps, k) ∧ (∃ args, Inputs ps args) ∧
      ∀ args, Inputs ps args → ∃ v, Inputs [k] [v] ∧ Returns ts js ds i j args v ∧
        Inputs (ps ++ [k]) (args ++ [v]) ∧
        ∀ w, invoke ts js ds i args = some (.ok w) → v = w

theorem Agrees.typed (a : Agrees ts js ds) (correct : Source.TypedProgram ts) :
    TypedProgram ts js ds := by
  refine ⟨a.correct_iff.mpr correct.1, ?_⟩
  intro i j mem
  obtain ⟨ps, k, sig, _, exampleArgs, total⟩ := correct.results a.read mem
  refine ⟨ps, k, (a.signature_eq i).trans sig, exampleArgs, ?_⟩
  intro args ok
  obtain ⟨v, outcome, valid, post, unique⟩ := total args ok
  exact ⟨v, valid, (a.returns_iff args v).mpr outcome, post,
    fun w h => unique w ((a.invoke_eq _ _).symm.trans h)⟩

def DeclarationTotal (ts js : List Nat) (ds : List Decl) (d : Decl) : Prop :=
  if d.predicate then
    ∃ p, guardAtId ts js ds d.id = some p ∧ ∀ v : Value, v.Valid → accepts p.domain v.tag →
      ∃ b, (callGuard p v).run = some b ∧ (b = true ↔ accepts p.target v.tag)
  else ∃ ps k, signatureOf ts js ds d.id = some (ps, k) ∧ (∃ xs, Inputs ps xs) ∧
    ∀ xs, Inputs ps xs → ∃ v, Inputs [k] [v] ∧ invoke ts js ds d.id xs = some (.ok v) ∧
      ∀ w, invoke ts js ds d.id xs = some (.ok w) → v = w

theorem Agrees.each (a : Agrees ts js ds) (total : TotalSpecifications ts) :
    ∀ d ∈ ds, DeclarationTotal ts js ds d := by
  intro d member
  have orig := total.each a.read member
  by_cases flag : d.predicate
  · have ht : Task.guard d.id ∈ tasks ds :=
      List.mem_filterMap.mpr ⟨d, member, by simp [flag]⟩
    simpa only [DeclarationTotal, Source.DeclarationTotal, ite_eq_left flag, a.guard_eq ht] using orig
  · simpa only [DeclarationTotal, Source.DeclarationTotal, ite_eq_right flag, Callable,
      a.signature_eq, a.invoke_eq] using orig

-- With uniqueness and specification totality, the emitted specification
-- answers for every candidate, even one the implementation never returns.
theorem Agrees.exact_decision (a : Agrees ts js ds)
    (unique : UniquelySpecified ts) (total : TotalSpecifications ts)
    (member : Task.pair i j ∈ tasks ds) {ps : List Kind} {k : Kind} {args : List Datum}
    (body : signatureOf ts js ds i = some (ps, k)) (valid : Inputs ps args) :
    ∃ v, Inputs [k] [v] ∧ Returns ts js ds i j args v ∧
      ∀ w, Inputs [k] [w] → ∀ b,
        (invoke ts js ds j (args ++ [w]) = some (.ok (.bool b)) ↔ (b = true ↔ v = w)) := by
  rw [a.signature_eq] at body
  simpa only [a.invoke_eq, a.returns_iff] using
    Source.exact_decision unique total a.read member body valid

end Source.JavaScript
