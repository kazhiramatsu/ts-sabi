import Assertions
import EffectRead

/- A private predicate may precede one exported assertion. Every token
   of both function bodies is read independently on each side. The JS
   reader has no parameter or result types. -/
namespace ECMA.Assertions
open Source Primitive

namespace Reader

-- Source.group handles restricted return. Preserve the independent
-- throw restriction before trivia is discarded. Assertion signatures
-- cannot break after 'asserts' or before the predicate's 'is'.
private def lines (line : Bool) : List Nat → Bool
  | [] => true
  | 116 :: 104 :: 114 :: 111 :: 119 :: rest
  | 97 :: 115 :: 115 :: 101 :: 114 :: 116 :: 115 :: rest =>
    !(rest.takeWhile space).any lineEnd && lines false rest
  | 105 :: 115 :: rest => (!line || rest.head?.any wordUnit) && lines false rest
  | c :: rest => lines (space c && (line || lineEnd c)) rest

def items (text : List Nat) : Option (List Item) := do
  _root_.guard ((text.all fun c => c < 128 && ![35,47,92,96].contains c) && lines false text)
  group [] [] (← lex text)

def binding (id : List Nat) : Bool :=
  Effect.Reader.binding id &&
    !["Error", "TypeError", "RangeError", "ReferenceError"].any (fun name => id == letters name)

def domain : Nat → List Item → Option Domain
  | 0, _ => none
  | fuel + 1, raw =>
    let atom : List Item → Option Domain := fun items =>
      match items with
      | [.group 40 inner] => domain fuel inner
      | [.word id] =>
        if id == letters "object" then some .object
        else if id == letters "unknown" then some .unknown
        else (readType 1 items).map .primitive
      | _ => none
    let inter := fun items => chain (Item.atCode 38) atom Domain.inter items
    chain (Item.atCode 124) inter Domain.union raw

structure Scope where
  input : List Nat
  helper : Option (List Nat)

private def equal : Item → Bool
  | .equal .. => true
  | _ => false

def condition (sc : Scope) : Nat → List Item → Option Condition
  | 0, _ => none
  | fuel + 1, raw =>
    let atom : List Item → Option Condition := fun part =>
      match part with
      | [.group 40 inner] => condition sc fuel inner
      | [.word id, .group 40 [.word arg]] => do
        _root_.guard (sc.helper == some id && arg == sc.input)
        return .call
      | .punct 33 :: tail => do
        _root_.guard (!tail.any equal)
        return .neg (← condition sc fuel tail)
      | other =>
        if let [.word id] := other then
          if id == sc.input then some .input
          else (readExpr sc.input true fuel other).map .test
        else (readExpr sc.input true fuel other).map .test
    let both := chain (fun t => match t with | .andOp => true | _ => false) atom Condition.both
    chain (fun t => match t with | .orOp => true | _ => false) both Condition.either raw

private def constructorKind (name : List Nat) : Option ErrorKind :=
  if name == letters "Error" then some .error
  else if name == letters "TypeError" then some .typeError
  else if name == letters "RangeError" then some .rangeError
  else if name == letters "ReferenceError" then some .referenceError
  else none

private def reason (input : List Nat) : List Item → Option Reason
  | [.quoted raw] => do return .text (← decode raw)
  | [.word id] => if id == input then some .argument else none
  | [.word kw, .word id, .group 40 args] => do
    _root_.guard (kw == letters "new")
    let msg ← match args with
      | [] => some []
      | [.quoted raw] => decode raw
      | _ => none
    return .error (← constructorKind id) msg
  | _ => none

private def abrupt (input : List Nat) (raw : List Item) : Option (Exit × List Item) := do
  let .word kw :: tokens := raw | none
  let (args, .punct 59 :: rest) := tokens.span fun item => !item.atCode 59 | none
  if kw == letters "return" && args.isEmpty then return (.returned, rest)
  _root_.guard (kw == letters "throw")
  return (.threw (← reason input args), rest)

private def arm (input : List Nat) : List Item → Option (Exit × List Item)
  | .group 123 items :: rest => do
    let (e, []) ← abrupt input items | none
    return (e, rest)
  | items => abrupt input items

def body (sc : Scope) : Nat → List Item → Option Body
  | _, [] => some (.exit .returned)
  | 0, _ => none
  | fuel + 1, .word kw :: .group 40 test :: rest => do
    _root_.guard (kw == letters "if")
    let cond ← condition sc fuel test
    let (yes, rest) ← arm sc.input rest
    if rest.head?.any (Item.named "else") then
      let (no, []) ← arm sc.input rest.tail | none
      return .branch cond (.exit yes) (.exit no)
    return .branch cond (.exit yes) (← body sc fuel rest)
  | _ + 1, raw => do
    let (e, []) ← abrupt sc.input raw | none
    return .exit e

structure Declaration where
  name : List Nat
  input : List Nat
  inputType : List Item
  result : List Item
  code : List Item

private def header (typed : Bool) (raw : List Item) : Option (Declaration × List Item) := do
  let .word kw :: .word name :: .group 40 (.word input :: args) :: rest := raw | none
  _root_.guard (kw == letters "function" && binding name && binding input)
  if !typed then
    _root_.guard args.isEmpty
    let .group 123 code :: tail := rest | none
    return (⟨name, input, [], [], code⟩, tail)
  let .punct 58 :: argType := args | none
  let .punct 58 :: signature := rest | none
  let (result, .group 123 code :: tail) := signature.span (fun item =>
    match item with | .group 123 _ => false | _ => true) | none
  return (⟨name, input, argType, result, code⟩, tail)

private def declarations (typed : Bool) (text : List Nat) :
    Option (Option Declaration × Declaration) := do
  let input ← items text
  let (helper, rest) ← if input.head?.any (Item.named "function") then do
    let (h, rest) ← header typed input
    some (some h, rest)
  else some (none, input)
  let .word pub :: rest := rest | none
  _root_.guard (pub == letters "export")
  let (main, []) ← header typed rest | none
  _root_.guard (!helper.any fun h => h.name == main.name || h.name == main.input)
  return (helper, main)

private def predicate (fuel : Nat) (h : Declaration) : Option PredicateBody := do
  let .word ret :: expr := h.code | none
  _root_.guard (ret == letters "return" && expr.getLast?.any (Item.atCode 59))
  return ⟨h.name, h.input, ← readExpr h.input true fuel expr.dropLast⟩

private def target (fuel : Nat) (input : Domain) (raw : List Item) : Option Domain := do
  let .word isKw :: t := raw | none
  _root_.guard (isKw == letters "is")
  let result ← domain fuel t
  _root_.guard (result.subset input)
  return result

private def typedHelper (fuel : Nat) (h : Declaration) : Option Helper := do
  let .word subject :: result := h.result | none
  _root_.guard (subject == h.input)
  let d ← domain fuel h.inputType
  return ⟨← predicate fuel h, d, ← target fuel d result⟩

private def assertion (fuel : Nat) (h : Option PredicateBody) (decl : Declaration) :
    Option AssertionBody := do
  let sc : Scope := ⟨decl.input, h.map PredicateBody.name⟩
  return ⟨decl.name, decl.input, ← body sc fuel decl.code⟩

private def calls : Condition → Bool
  | .call => true
  | .neg e => calls e
  | .both l r | .either l r => calls l || calls r
  | _ => false

private def usesGuard : Body → Bool
  | .exit _ => false
  | .branch c l r => calls c || usesGuard l || usesGuard r

def source (text : List Nat) : Option File := do
  let fuel := text.length
  let (helper, main) ← declarations true text
  let h ← match helper with
    | some d => (typedHelper fuel d).map some
    | none => some none
  let .word kw :: .word subject :: rest := main.result | none
  _root_.guard (kw == letters "asserts" && subject == main.input)
  let d ← domain fuel main.inputType
  let claim ← if rest.isEmpty then some Claim.truth else (target fuel d rest).map Claim.typed
  let code ← assertion fuel (h.map Helper.code) main
  _root_.guard (!usesGuard code.body || h.any (fun p => d.subset p.domain))
  return ⟨h, code, d, claim⟩

def emitted (text : List Nat) : Option Script := do
  let fuel := text.length
  let (helper, main) ← declarations false text
  let h ← match helper with
    | some d => (predicate fuel d).map some
    | none => some none
  return ⟨h, ← assertion fuel h main⟩

end Reader

def readTS (text : List Nat) : Option File := do
  let f ← Reader.source text
  if f.guardName == some f.name then none else some f

def readJS := Reader.emitted

def readPair (ts js : List Nat) : Option File := do
  let f ← readTS ts
  let emitted ← readJS js
  if f.script = emitted then some f else none

def check (ts js : List Nat) := (readPair ts js).any File.verify

def Corresponds (ts js : List Nat) (f : File) :=
  readTS ts = some f ∧ readJS js = some f.script

def Agrees (ts js : List Nat) (f : File) (r : Role) :=
  ∀ v, (readTS ts).map (fun source => source.script.execute r v) = some (f.script.execute r v) ∧
    (readJS js).map (fun emitted => emitted.execute r v) = some (f.script.execute r v)

def CorrectAt (ts js : List Nat) (f : File) (index : Nat) : Prop :=
  ∃ r, f.roles[index]? = some r ∧ f.names[index]? = some (f.nameOf r) ∧
    Agrees ts js f r ∧ f.Valid r

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ r ∈ f.roles, Agrees ts js f r ∧ f.Valid r

def CounterexampleAt (ts js : List Nat) (f : File) (index : Nat) (o : Observation) : Prop :=
  ∃ r, f.roles[index]? = some r ∧ f.names[index]? = some (f.nameOf r) ∧
    Agrees ts js f r ∧ o = f.observe r o.sample ∧
    (f.domainOf r).Accepts o.sample.value ∧ ¬ f.Satisfies r o.sample.value

def Counterexample (ts js : List Nat) (f : File) (o : Observation) :=
  ∃ index, CounterexampleAt ts js f index o

variable {ts js : List Nat} {f : File} {i : Nat} {o : Observation}

theorem readPair_iff : readPair ts js = some f ↔ Corresponds ts js f := by
  constructor
  · intro accepted
    obtain ⟨g, src, rest⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨emitted, actual, ok⟩ := Option.bind_eq_some_iff.mp rest
    split at ok
    · cases ok
      subst emitted
      exact ⟨src, actual⟩
    · contradiction
  · intro paired
    simp [readPair, paired.1, paired.2]

theorem Corresponds.agrees (pair : Corresponds ts js f) (r : Role) : Agrees ts js f r := by
  intro v
  simp [pair.1, pair.2]

theorem Corresponds.same (pair : Corresponds ts js f) (other : Corresponds ts js g) :
    f = g := Option.some.inj (pair.1.symm.trans other.1)

theorem Corresponds.hidden (pair : Corresponds ts js f) {name : List Nat}
    (privateName : f.guardName = some name) (v : Input) :
    (readTS ts).bind (fun source => source.script.invoke name v) = none ∧
    (readJS js).bind (fun emitted => emitted.invoke name v) = none := by
  obtain ⟨g, _, eq⟩ := Option.bind_eq_some_iff.mp pair.1
  split at eq
  · contradiction
  · rename_i good
    cases eq
    have distinct : name ≠ f.main.name := by simpa [privateName, File.name] using good
    simp [pair.1, pair.2, File.script, Script.invoke, distinct]

theorem Corresponds.correctAt (pair : Corresponds ts js f)
    (ok : f.verdicts[i]? = some none) : CorrectAt ts js f i := by
  obtain ⟨r, here, good⟩ := File.verdict_at.mp ok
  exact ⟨r, here, File.name_at here, pair.agrees r, (f.verdict_iff r).mp good⟩

theorem Corresponds.exposesAt (pair : Corresponds ts js f)
    (hit : f.verdicts[i]? = some (some o)) : CounterexampleAt ts js f i o := by
  obtain ⟨r, here, bad⟩ := File.verdict_at.mp hit
  exact ⟨r, here, File.name_at here, pair.agrees r, File.issue_sound bad⟩

theorem Corresponds.refutedAt (pair : Corresponds ts js f)
    (hit : f.verdicts[i]? = some (some o)) : ¬ CorrectAt ts js f i := by
  obtain ⟨r, here, _, _, _, inside, failed⟩ := pair.exposesAt hit
  rintro ⟨s, there, _, _, valid⟩
  obtain rfl := Option.some.inj (here.symm.trans there)
  exact failed (valid _ inside)

theorem Corresponds.refutedProgram (pair : Corresponds ts js f)
    (hit : f.verdicts[i]? = some (some o)) : ¬ProgramCorrect ts js := by
  rintro ⟨g, other, all⟩
  obtain rfl := pair.same other
  obtain ⟨r, here, bad⟩ := File.verdict_at.mp hit
  exact File.not_valid bad (all r (List.mem_of_getElem? here)).2

theorem Corresponds.correct (pair : Corresponds ts js f)
    (ok : f.verify = true) : ProgramCorrect ts js :=
  ⟨f, pair, fun r member => ⟨pair.agrees r, (f.verify_iff.mp ok) r member⟩⟩

theorem Corresponds.allProved (pair : Corresponds ts js f)
    (ok : f.verdicts.all Option.isNone = true) : ProgramCorrect ts js := by
  apply pair.correct
  simpa [File.verdicts, File.verify, Function.comp_def] using ok

theorem Corresponds.exposes (pair : Corresponds ts js f)
    (hit : f.counterexample = some o) : Counterexample ts js f o := by
  obtain ⟨index, bad⟩ := File.counterexample_at hit
  exact ⟨index, pair.exposesAt bad⟩

theorem Corresponds.refuted (pair : Corresponds ts js f)
    (hit : f.counterexample = some o) : ¬ProgramCorrect ts js := by
  obtain ⟨index, bad⟩ := File.counterexample_at hit
  exact pair.refutedProgram bad

theorem program_iff : check ts js = true ↔ ProgramCorrect ts js := by
  constructor
  · intro ok
    obtain ⟨file, found, valid⟩ := (Option.any_eq_true ..).mp ok
    exact (readPair_iff.mp found).correct valid
  · rintro ⟨file, pair, all⟩
    have good := file.verify_iff.mpr (fun r mem => (all r mem).2)
    simp [check, readPair_iff.mpr pair, good]

end ECMA.Assertions
