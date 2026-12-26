import ObjectFactorySpec
import ObjectLocalSyntax

/- Parse the entire module in each language. The lexical binding in
   instanceof must be the inner class name of a named expression, and
   the new expression must use its outer const. Class declarations in
   the body and at module scope are distinct forms in both readers. -/
namespace ECMA.Objects.Factory
open Source

namespace Reader
open Locals.Reader (annotation binding items parameter term)

private def signature (name : String) : List Item → Bool
  | [.word method, .group 40 args, .punct 58, .word ty] =>
    method == letters name && ty == letters "boolean" &&
      Post.parameter true (letters "other") "object" args
  | _ => false

private def cell (typed : Bool) (stream : List Item) : Option (List Item) := do
  if !typed then return stream
  let .word iface :: .word id :: .group 123 fields :: rest := stream | none
  let [[.word ro, .word value, .punct 58, .word big], same, owns, []] :=
    fields.splitOnP (Item.atCode 59) | none
  _root_.guard (iface == letters "interface" && id == letters "Cell" &&
    ro == letters "readonly" && value == letters "value" && big == letters "bigint" &&
    signature "same" same && signature "owns" owns)
  some rest

private def returned (body : List Item) : Option (List Item) := do
  let [.word ret :: expr, []] := body.splitOnP (Item.atCode 59) | none
  _root_.guard (ret == letters "return")
  some expr

private def slot (field : Ident) : List Item → Bool
  | [.word receiver, .punct 46, .punct 35, .word name] =>
    receiver == letters "this" && name == field
  | _ => false

private def test (typed : Bool) (method : String) (raw : List Item) :
    Option (List Item × List Item) := do
  let .word name :: .group 40 args :: rest := raw | none
  _root_.guard (name == letters method && Post.parameter typed (letters "other") "object" args)
  let .group 123 body :: tail ← annotation typed "boolean" rest | none
  return (← returned body, tail)

private structure ClassDef where
  name : Ident
  field : Ident
  arg : Ident
  init : Locals.Expr

private def readClass (typed : Bool) (fuel : Nat) (raw : List Item) :
    Option (ClassDef × List Item) := do
  let .word keyword :: .word name :: .group 123 members :: remaining := raw | none
  let .punct 35 :: .word field :: rest := members | none
  _root_.guard (keyword == letters "class" && binding name && name != letters "other" &&
    Effect.Reader.binding field && field != letters "constructor")
  let .punct 59 :: .word ctor :: .group 40 args :: .group 123 body :: .word get ::
      .word value :: .group 40 [] :: more ← annotation typed "bigint" rest | none
  let arg ← parameter typed args
  let [lhs, rhs] := body.splitOnP (Item.atCode 61) | none
  let [expr, []] := rhs.splitOnP (Item.atCode 59) | none
  _root_.guard (ctor == letters "constructor" && slot field lhs &&
    get == letters "get" && value == letters "value")
  let .group 123 getter :: tail ← annotation typed "bigint" more | none
  _root_.guard (slot field (← returned getter))
  let ([.word other, .word op, .word localName], last) ← test typed "same" tail | none
  let ([.punct 35, .word id, .word check, .word target], []) ← test typed "owns" last | none
  _root_.guard (other == letters "other" && op == letters "instanceof" && localName == name &&
    id == field && check == letters "in" && target == other)
  return (⟨name, field, arg, ← term fuel (some arg) expr⟩, remaining)

private def definition (typed : Bool) (fuel : Nat) (outer : Option ClassDef)
    (body : List Item) : Option (Definition × ClassDef × Ident × List Item) := do
  if let some cls := outer then return (.shared, cls, cls.name, body)
  if let .word kw :: .word box :: .punct 61 :: raw := body then
    _root_.guard (kw == letters "const" && binding box)
    let (cls, .punct 59 :: rest) ← readClass typed fuel raw | none
    _root_.guard (box != cls.name)
    return (.expression box, cls, box, rest)
  let (cls, rest) ← readClass typed fuel body
  return (.declaration, cls, cls.name, rest)

private def earlierArg (typed : Bool) (raw : List Item) : Bool :=
  if !typed then Post.parameter false (letters "earlier") "Cell" raw
  else match raw with
    | [.word name, .punct 58, .word ty, .punct 124, .word missing] =>
      name == letters "earlier" && ty == letters "Cell" && missing == letters "undefined"
    | _ => false

private def callIs (self method other : String) : List Item → Bool
  | [.word name, .punct 46, .word fn, .group 40 [.word arg]] =>
    name == letters self && fn == letters method && arg == letters other
  | _ => false

private def requirement (reverse : Bool) (method : String) (raw : List Item) : Option Bool := do
  let (positive, call) := match raw with
    | .punct 33 :: rest => (false, rest)
    | _ => (true, raw)
  let (self, other) := if reverse then ("earlier", "result") else ("result", "earlier")
  _root_.guard (callIs self method other call)
  some positive

private def conjunction : Item → Bool
  | .andOp => true
  | _ => false

private def specification (typed : Bool) (fuel : Nat) (name input : Ident)
    (raw : List Item) : Option Postcondition := do
  let .word fn :: .word id :: .group 40 params :: more := raw | none
  let [arg, result, earlier] := params.splitOnP (Item.atCode 44) | none
  _root_.guard (fn == letters "function" && id == name ++ letters "_ensures" &&
    Post.parameter typed input "bigint" arg && Post.parameter typed (letters "result") "Cell" result &&
    earlierArg typed earlier && input != letters "result" && input != letters "earlier")
  let [.group 123 body] ← annotation typed "boolean" more | none
  let [.word obj :: .punct 46 :: .word key :: .equal true true :: expr, same, owns,
       [.group 40 [.word old, .equal true true, .word missing, .orOp, .group 40 clauses]]] :=
    (← returned body).splitOnP conjunction | none
  _root_.guard (obj == letters "result" && key == letters "value" &&
    callIs "result" "same" "result" same && callIs "result" "owns" "result" owns &&
    old == letters "earlier" && missing == letters "undefined")
  let [a, b, c, d] := clauses.splitOnP conjunction | none
  return ⟨← term fuel (some input) expr, ← requirement false "same" a, ← requirement false "owns" b,
    ← requirement true "same" c, ← requirement true "owns" d⟩

def read (typed : Bool) (text : List Nat) : Option File := do
  let raw ← cell typed (← items text)
  let (outer, stream) ←
    if raw.head?.any (Item.named "class") then do
      let (cls, rest) ← readClass typed text.length raw
      pure (some cls, rest)
    else pure (none, raw)
  let .word pub :: .word fn :: .word name :: .group 40 args :: tail := stream | none
  _root_.guard (pub == letters "export" && fn == letters "function" && binding name)
  let input ← parameter typed args
  let .group 123 body :: post ← annotation typed "Cell" tail | none
  let (form, cls, target, code) ← definition typed text.length outer body
  let [.word alloc, .word ctor, .group 40 actual] ← returned code | none
  _root_.guard (alloc == letters "new" && ctor == target && target != input &&
    cls.name != name && cls.name != name ++ letters "_ensures" && cls.name != letters "Cell")
  let p : Program := ⟨name, input, form, cls.name, cls.field, cls.arg, cls.init,
    ← term text.length (some input) actual⟩
  return ⟨p, ← specification typed text.length name input post⟩

end Reader

def readTS := Reader.read true
def readJS := Reader.read false

def Corresponds (ts js : List Nat) (f : File) :=
  readTS ts = some f ∧ readJS js = some f

def readPair (ts js : List Nat) : Option File := do
  let f ← readTS ts
  let g ← readJS js
  if f = g then some f else none

def check (ts js : List Nat) := (readPair ts js).any File.verify

def runFile (reading : Option File) (name : Ident) (xs : List Int) : Action (List Ref) :=
  match reading with
  | some f => if name = f.name then f.program.run xs else unsupported
  | none => unsupported

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ s, Locals.Realm s → ∀ xs,
    runFile (readTS ts) f.name xs s = some (f.program.outcome s xs) ∧
    runFile (readJS js) f.name xs s = some (f.program.outcome s xs) ∧
    Satisfies f s xs

variable {ts js : List Nat} {f : File}

theorem readPair_iff : readPair ts js = some f ↔ Corresponds ts js f := by
  constructor
  · intro accepted
    obtain ⟨a, source, rest⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨b, emission, checked⟩ := Option.bind_eq_some_iff.mp rest
    split at checked
    · cases checked
      subst b
      exact ⟨source, emission⟩
    contradiction
  · intro pair
    simp [readPair, pair.1, pair.2]

theorem Corresponds.run_eq (pair : Corresponds ts js f) (name : Ident) (xs : List Int) :
    runFile (readTS ts) name xs = runFile (readJS js) name xs := by
  rw [pair.1, pair.2]

theorem Corresponds.private_name (pair : Corresponds ts js f) {name : Ident}
    (hidden : name ≠ f.name) (xs : List Int) :
    runFile (readTS ts) name xs = unsupported ∧ runFile (readJS js) name xs = unsupported := by
  simp [runFile, pair.1, pair.2, hidden]

theorem Corresponds.executed (pair : Corresponds ts js f) (s : Heap) (xs : List Int) :
    runFile (readTS ts) f.name xs s = some (f.program.outcome s xs) ∧
    runFile (readJS js) f.name xs s = some (f.program.outcome s xs) := by
  simp [runFile, pair.1, pair.2, Program.executed_all]

theorem Corresponds.correct (pair : Corresponds ts js f) (verified : f.verify = true) :
    ProgramCorrect ts js := by
  refine ⟨f, pair, fun s ok xs => ?_⟩
  obtain ⟨src, dst⟩ := pair.executed s xs
  exact ⟨src, dst, f.satisfies_iff.mp verified s ok xs⟩

def Counterexample (ts js : List Nat) (f : File) (o : Observation) : Prop :=
  let s : Heap := fun _ => {}
  let xs := inputs o.input o.earlier
  let out := f.program.outcome s xs
  runFile (readTS ts) f.name xs s = some out ∧
  runFile (readJS js) f.name xs s = some out ∧
  extract out.heap o.input (index o.earlier) (prior o.earlier) = some o ∧
  f.holds o = false

theorem Corresponds.exposes {o : Observation} (pair : Corresponds ts js f)
    (hit : f.counterexample = some o) : Counterexample ts js f o := by
  obtain ⟨src, dst⟩ := pair.executed (fun _ => {}) (inputs o.input o.earlier)
  obtain ⟨eq, failed⟩ := File.counterexample_correct hit
  have observed := f.program.observed (s := fun _ => {}) rfl _ (inputs_at o.input o.earlier)
    (prior_ok o.earlier)
  rw [show (prior o.earlier).isSome = o.earlier by cases o.earlier <;> rfl] at observed
  exact ⟨src, dst, observed.trans (congrArg some eq.symm), failed⟩

theorem Corresponds.refuted {o : Observation} (pair : Corresponds ts js f)
    (hit : f.counterexample = some o) : ¬ProgramCorrect ts js := by
  rintro ⟨g, other, all⟩
  obtain rfl := Option.some.inj (pair.1.symm.trans other.1)
  have yes := f.satisfies_iff.mpr (fun s ok xs => (all s ok xs).2.2)
  simp [File.verify, hit] at yes

theorem program_iff : check ts js = true ↔ ProgramCorrect ts js := by
  constructor
  · intro ok
    obtain ⟨file, found, yes⟩ := (Option.any_eq_true ..).mp ok
    exact (readPair_iff.mp found).correct yes
  · rintro ⟨file, pair, all⟩
    have verified := file.satisfies_iff.mpr (fun s ok xs => (all s ok xs).2.2)
    simp [check, readPair_iff.mpr pair, verified]

end ECMA.Objects.Factory
