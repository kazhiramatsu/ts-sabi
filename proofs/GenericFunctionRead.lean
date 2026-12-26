import GenericFunction
import OverloadRead

/- A module of unary exported functions, each with its own type variable.
   No imports, calls, mutable state, property lookups or host bindings.
   A trailing TypeScript assertion is erased, never used to infer a
   runtime tag or a refinement. JavaScript must be read independently. -/
namespace ECMA.GenericFunctions
open Source
open ECMA.Assertions (Input Domain Condition)
open ECMA.Overloads (Script Answer Body)

def closed : Condition → Bool
  | .input | .test _ => true
  | .call => false
  | .neg c => closed c
  | .both l r | .either l r => closed l && closed r

def pureBody : Body → Bool
  | .output _ => true
  | .branch cond yes no => closed cond && pureBody yes && pureBody no

theorem closed_condition {c : Condition} (ok : closed c = true)
    (helper : Primitive.Expr) (v : Input) :
    c.run helper v = c.run (.lit false) v := by
  induction c with
  | input | test => rfl
  | call => contradiction
  | neg _ ih => simp [Assertions.Condition.run, ih ok]
  | both _ _ l r | either _ _ l r =>
    obtain ⟨a,b⟩ := (Bool.and_eq_true ..).mp ok
    simp [Assertions.Condition.run, l a, r b]

-- Even supplying a different guard to the shared condition interpreter
-- cannot change the answer of an accepted script.
def runWith (helper : Primitive.Expr) (v : Input) : Body → Overloads.Returned
  | .output r => r.run v
  | .branch c yes no =>
    if c.run helper v then runWith helper v yes else runWith helper v no

theorem independent {b : Body} (ok : pureBody b = true)
    (helper : Primitive.Expr) (v : Input) : runWith helper v b = b.run v := by
  induction b with
  | output => rfl
  | branch _ _ _ l r =>
    simp only [pureBody, Bool.and_eq_true] at ok
    simp [runWith, Overloads.Body.run, closed_condition ok.1.1 helper v, l ok.1.2, r ok.2]

namespace Reader

-- A line terminator before 'as' would change statement boundaries.
-- A pair of question marks must be contiguous for nullish coalescing.
private def clean (line : Bool) : List Nat → Bool
  | [] => true
  | 63 :: 63 :: rest => clean false rest
  | 63 :: _ => false
  | 97 :: 115 :: rest => (!line || rest.head?.any wordUnit) && clean false rest
  | c :: rest => clean (space c && (line || lineEnd c)) rest

private def items (text : List Nat) : Option (List Item) := do
  _root_.guard (clean false text)
  Overloads.Reader.items text

private def binding := Assertions.Reader.binding

private def typeName (id : List Nat) : Bool :=
  binding id && (Assertions.Reader.domain 1 [.word id]).isNone &&
    !["any", "intrinsic", "readonly", "infer", "keyof", "as"].any (fun n => id == letters n)

def ty (parameter : List Nat) : Nat → List Item → Option Ty
  | 0, _ => none
  | fuel + 1, raw =>
    let atom : List Item → Option Ty := fun items =>
      match items with
      | [.group 40 inner] => ty parameter fuel inner
      | [.word id] =>
        if id == parameter then some .param
        else (Assertions.Reader.domain 1 items).map .concrete
      | _ => none
    let both := fun terms => chain (Item.atCode 38) atom Ty.inter terms
    chain (Item.atCode 124) both Ty.union raw

private def parameter (limit : Nat) (raw : List Item) :
    Option (List Nat × Domain × List Item) := do
  let .punct 60 :: .word name :: tokens := raw | none
  _root_.guard (typeName name)
  let (bound, .punct 62 :: tail) := tokens.span (fun i => !i.atCode 62) | none
  if bound.isEmpty then return (name, .unknown, tail)
  let .word extendsKw :: terms := bound | none
  _root_.guard (extendsKw == letters "extends")
  return (name, ← Assertions.Reader.domain limit terms, tail)

-- Strip only a complete suffix with a supported identifier. The code
-- preceding it must itself be an accepted pure return expression.
private def erase (param : Option (List Nat)) (raw : List Item) : Option (List Item) := do
  let some name := param | return raw
  let (value, casts) := raw.span fun i => !i.named "as"
  if casts.isEmpty then return raw
  let target := fun t => t == name || t == letters "unknown" || t == letters "any"
  match casts with
  | [.word _, .word t] =>
    _root_.guard (target t)
    return value
  | [.word _, .word intermediate, .word kw, .word t] =>
    _root_.guard (kw == letters "as" && intermediate != name && target intermediate && t == name)
    return value
  | _ => none

private def answer (input : List Nat) (fuel : Nat) (param : Option (List Nat))
    (raw : List Item) : Option Body := do
  let terms := stripParens fuel (← erase param (stripParens fuel raw))
  if let .word id :: .punct 63 :: .punct 63 :: right := terms then
    _root_.guard (id == input && !right.any fun token =>
      match token with | .andOp | .orOp => true | _ => false)
    let fallback ← Overloads.Reader.answer input fuel right
    return .branch (.test (.missing .either)) (.output fallback) (.output (.literal .argument))
  return .output (← Overloads.Reader.answer input fuel terms)

private def returned (input : List Nat) (fuel : Nat) (param : Option (List Nat))
    (raw : List Item) : Option (Body × List Item) := do
  let .word ret :: terms := raw | none
  _root_.guard (ret == letters "return")
  let (value, .punct 59 :: rest) := terms.span fun t => !t.atCode 59 | none
  return (← answer input fuel param value, rest)

private def arm (input : List Nat) (fuel : Nat) (param : Option (List Nat)) :
    List Item → Option (Body × List Item)
  | .group 123 block :: rest => do
    let (b, []) ← returned input fuel param block | none
    return (b, rest)
  | raw => returned input fuel param raw

def body (input : List Nat) (fuel : Nat) (param : Option (List Nat)) :
    Nat → List Item → Option Body
  | 0, _ => none
  | left + 1, raw => do
    if raw.head?.any (Item.named "if") then
      let .group 40 test :: tail := raw.tail | none
      let cond ← Assertions.Reader.condition ⟨input, none⟩ fuel test
      let (yes, rest) ← arm input fuel param tail
      if rest.head?.any (Item.named "else") then
        let (no, []) ← arm input fuel param rest.tail | none
        return .branch cond yes no
      return .branch cond yes (← body input fuel param left rest)
    let (out, []) ← returned input fuel param raw | none
    return out

private def head (raw : List Item) : Option (List Nat × List Item) := do
  let .word pub :: .word kw :: .word id :: tail := raw | none
  _root_.guard (pub == letters "export" && kw == letters "function" && binding id)
  return (id, tail)

def typed (fuel : Nat) : Nat → List Item → Option (List Function)
  | _, [] => some []
  | 0, _ => none
  | left + 1, raw => do
    let (name, rest) ← head raw
    let (param, upper, .group 40 (.word input :: .punct 58 :: arg) :: .punct 58 :: terms)
      ← parameter fuel rest | none
    _root_.guard (binding input && input != letters "as")
    let (result, .group 123 code :: tail) := terms.span (fun t =>
      match t with | .group 123 _ => false | _ => true) | none
    let source : Script := ⟨name, input, ← body input fuel (some param) (code.length + 1) code⟩
    let fn : Function := ⟨source, param, upper, ← ty param fuel arg, ← ty param fuel result⟩
    return fn :: (← typed fuel left tail)

def plain (fuel : Nat) : Nat → List Item → Option (List Script)
  | _, [] => some []
  | 0, _ => none
  | left + 1, raw => do
    let (name, .group 40 [.word input] :: .group 123 code :: tail) ← head raw | none
    _root_.guard (binding input && input != letters "as")
    let emitted : Script := ⟨name, input, ← body input fuel none (code.length + 1) code⟩
    return emitted :: (← plain fuel left tail)

def source (text : List Nat) : Option File := do
  let raw ← items text
  return ⟨← typed text.length (raw.length + 1) raw⟩

def emitted (text : List Nat) : Option (List Script) := do
  let raw ← items text
  plain text.length (raw.length + 1) raw

end Reader

def accepted (scripts : List Script) :=
  !scripts.isEmpty && decide (scripts.map Script.name).Nodup && scripts.all (fun p => pureBody p.body)

def readTS (text : List Nat) := (Reader.source text).filter (fun f => accepted f.scripts)
def readJS (text : List Nat) := (Reader.emitted text).filter accepted

def readPair (ts js : List Nat) : Option File := do
  let f ← readTS ts
  let code ← readJS js
  if f.scripts = code then some f else none

def typeCheck (ts : List Nat) := (readTS ts).any File.verify
def check (ts js : List Nat) := (readPair ts js).any File.verify

def Parsed (ts : List Nat) (f : File) :=
  Reader.source ts = some f ∧ accepted f.scripts = true

def TypeCorrect (ts : List Nat) :=
  ∃ f, Parsed ts f ∧ f.Valid

def TypeCorrectAt (ts : List Nat) (f : File) (i : Nat) :=
  Parsed ts f ∧ ∃ fn, f.functions[i]? = some fn ∧ f.names[i]? = some fn.body.name ∧ fn.Valid

def TypeCounterexampleAt (ts : List Nat) (f : File) (i : Nat) (w : Witness) :=
  Parsed ts f ∧
    ∃ fn, f.functions[i]? = some fn ∧ f.names[i]? = some fn.body.name ∧ fn.Reproduces w

def invoke (code : List Script) (name : List Nat) (v : Input) : Option Input :=
  (code.find? fun fn => fn.name == name).map (fun fn => fn.execute v)

def Corresponds (ts js : List Nat) (f : File) :=
  readTS ts = some f ∧ readJS js = some f.scripts

def Agrees (ts js : List Nat) :=
  ∀ name v, (readTS ts).bind (fun f => invoke f.scripts name v) =
    (readJS js).bind (fun code => invoke code name v)

def CorrectAt (ts js : List Nat) (f : File) (i : Nat) :=
  Corresponds ts js f ∧ Agrees ts js ∧ TypeCorrectAt ts f i

def CounterexampleAt (ts js : List Nat) (f : File) (i : Nat) (w : Witness) :=
  Corresponds ts js f ∧ Agrees ts js ∧ TypeCounterexampleAt ts f i w

def ProgramCorrect (ts js : List Nat) :=
  ∃ f, Corresponds ts js f ∧ Agrees ts js ∧ f.Valid

variable {ts js : List Nat} {f g : File} {i : Nat} {w : Witness} {fn : Function}

theorem readTS_iff : readTS ts = some f ↔ Parsed ts f := Option.filter_eq_some_iff

theorem Parsed.same (src : Parsed ts f) (other : Parsed ts g) : f = g :=
  Option.some.inj (src.1.symm.trans other.1)

theorem Parsed.distinct (src : Parsed ts f) : f.names.Nodup :=
  of_decide_eq_true ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp src.2).1).2

theorem Parsed.pure (src : Parsed ts f) (member : fn ∈ f.functions) :
    pureBody fn.body.body = true :=
  List.all_eq_true.mp ((Bool.and_eq_true ..).mp src.2).2 _ (List.mem_map_of_mem member)

private theorem named {scripts : List Script} {p : Script}
    (distinct : (scripts.map Script.name).Nodup) (mem : p ∈ scripts) :
    (scripts.find? fun item => item.name == p.name) = some p := by
  induction scripts with
  | nil => contradiction
  | cons s rest ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp mem with rfl | inside
    · simp
    · have different : s.name ≠ p.name :=
        fun same => fresh (List.mem_map.mpr ⟨p, inside, same.symm⟩)
      simp [different, ih tail inside]

theorem Parsed.invoked (src : Parsed ts f) (member : fn ∈ f.functions) (v : Input) :
    (readTS ts).bind (fun file => invoke file.scripts fn.body.name v) = some (fn.body.execute v) := by
  have lookup := named (scripts := f.scripts) (p := fn.body)
    src.distinct (List.mem_map_of_mem member)
  simp [readTS_iff.mpr src, invoke, lookup]

theorem Parsed.correctAt (src : Parsed ts f)
    (ok : f.verdicts[i]? = some none) : TypeCorrectAt ts f i := by
  obtain ⟨func, pos, good⟩ := File.verdict_at.mp ok
  exact ⟨src, func, pos, File.name_at pos, func.verdict_iff.mp good⟩

theorem Parsed.exposesAt (src : Parsed ts f)
    (hit : f.verdicts[i]? = some (some w)) : TypeCounterexampleAt ts f i w := by
  obtain ⟨func, pos, bad⟩ := File.verdict_at.mp hit
  exact ⟨src, func, pos, File.name_at pos, Function.reproduces bad⟩

theorem Parsed.refutedAt (src : Parsed ts f)
    (hit : f.verdicts[i]? = some (some w)) : ¬ TypeCorrectAt ts f i := by
  obtain ⟨_, func, here, _, bad⟩ := src.exposesAt hit
  rintro ⟨_, other, there, _, valid⟩
  obtain rfl := Option.some.inj (here.symm.trans there)
  exact bad.refutes valid

theorem Parsed.refutedProgram (src : Parsed ts f)
    (hit : f.verdicts[i]? = some (some w)) : ¬ TypeCorrect ts := by
  rintro ⟨file, other, valid⟩
  obtain rfl := src.same other
  obtain ⟨_, func, pos, _, bad⟩ := src.exposesAt hit
  exact bad.refutes (valid func (List.mem_of_getElem? pos))

theorem Parsed.allProved (src : Parsed ts f)
    (ok : f.verdicts.all Option.isNone = true) : TypeCorrect ts :=
  ⟨f, src, f.verify_iff.mp ok⟩

theorem type_iff : typeCheck ts = true ↔ TypeCorrect ts := by
  constructor
  · intro ok
    obtain ⟨file, parsed, valid⟩ := (Option.any_eq_true ..).mp ok
    exact (readTS_iff.mp parsed).allProved valid
  · rintro ⟨file, source, valid⟩
    exact (Option.any_eq_true ..).mpr ⟨file, readTS_iff.mpr source, file.verify_iff.mpr valid⟩

theorem readPair_iff : readPair ts js = some f ↔ Corresponds ts js f := by
  constructor
  · intro found
    obtain ⟨file, src, rest⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨scripts, out, eq⟩ := Option.bind_eq_some_iff.mp rest
    split at eq
    · cases eq
      subst scripts
      exact ⟨src, out⟩
    · contradiction
  · intro paired
    simp [readPair, paired.1, paired.2]

theorem Corresponds.parsed (pair : Corresponds ts js f) : Parsed ts f :=
  readTS_iff.mp pair.1

theorem Corresponds.agrees (pair : Corresponds ts js f) : Agrees ts js := by
  intro name v
  simp [pair.1, pair.2]

theorem Corresponds.correctAt (pair : Corresponds ts js f)
    (ok : f.verdicts[i]? = some none) : CorrectAt ts js f i :=
  ⟨pair, pair.agrees, pair.parsed.correctAt ok⟩

theorem Corresponds.exposesAt (pair : Corresponds ts js f)
    (hit : f.verdicts[i]? = some (some w)) : CounterexampleAt ts js f i w :=
  ⟨pair, pair.agrees, pair.parsed.exposesAt hit⟩

theorem Corresponds.refutedAt (pair : Corresponds ts js f)
    (hit : f.verdicts[i]? = some (some w)) : ¬ CorrectAt ts js f i :=
  fun valid => pair.parsed.refutedAt hit valid.2.2

theorem ProgramCorrect.typed (valid : ProgramCorrect ts js) : TypeCorrect ts := by
  obtain ⟨file, pair, _, good⟩ := valid
  exact ⟨file, pair.parsed, good⟩

theorem Corresponds.refutedProgram (pair : Corresponds ts js f)
    (hit : f.verdicts[i]? = some (some w)) : ¬ ProgramCorrect ts js :=
  fun ok => pair.parsed.refutedProgram hit ok.typed

theorem Corresponds.allProved (pair : Corresponds ts js f)
    (ok : f.verdicts.all Option.isNone = true) : ProgramCorrect ts js :=
  ⟨f, pair, pair.agrees, f.verify_iff.mp ok⟩

theorem program_iff : check ts js = true ↔ ProgramCorrect ts js := by
  constructor
  · intro ok
    obtain ⟨file, parsed, valid⟩ := (Option.any_eq_true ..).mp ok
    exact (readPair_iff.mp parsed).allProved valid
  · rintro ⟨file, pair, _, valid⟩
    exact (Option.any_eq_true ..).mpr ⟨file, readPair_iff.mpr pair, file.verify_iff.mpr valid⟩

theorem TypeCorrectAt.returns (ok : TypeCorrectAt ts f i) (pos : f.functions[i]? = some fn)
    (p : Refinement) (bound : Within fn.upper p) (v : Input) (typed : fn.argument.Accepts p v) :
    ∃ out, (readTS ts).bind (fun file => invoke file.scripts fn.body.name v) = some out ∧
      fn.result.Accepts p out := by
  obtain ⟨src, other, there, _, valid⟩ := ok
  obtain rfl := Option.some.inj (pos.symm.trans there)
  exact ⟨fn.body.execute v, src.invoked (List.mem_of_getElem? pos) v, valid p bound v typed⟩

theorem CorrectAt.returns (ok : CorrectAt ts js f i) (pos : f.functions[i]? = some fn)
    (p : Refinement) (bound : Within fn.upper p) (v : Input) (typed : fn.argument.Accepts p v) :
    ∃ out, (readTS ts).bind (fun file => invoke file.scripts fn.body.name v) = some out ∧
      (readJS js).bind (fun code => invoke code fn.body.name v) = some out ∧
      fn.result.Accepts p out := by
  obtain ⟨out, ran, result⟩ := ok.2.2.returns pos p bound v typed
  exact ⟨out, ran, (ok.2.1 _ _).symm.trans ran, result⟩

theorem CounterexampleAt.replay (bad : CounterexampleAt ts js f i w)
    (pos : f.functions[i]? = some fn) :
    Within fn.upper w.inst ∧ fn.argument.Accepts w.inst w.value ∧
    (readTS ts).bind (fun file => invoke file.scripts fn.body.name w.value) =
      some (w.returned.value w.value) ∧
    (readJS js).bind (fun code => invoke code fn.body.name w.value) =
      some (w.returned.value w.value) ∧
    ¬fn.result.Accepts w.inst (w.returned.value w.value) := by
  obtain ⟨_, agree, src, other, there, _, failed⟩ := bad
  obtain rfl := Option.some.inj (pos.symm.trans there)
  obtain ⟨allowed, inside, _, value, rejected⟩ := failed
  have actual := (src.invoked (List.mem_of_getElem? pos) w.value).trans (congrArg some value)
  exact ⟨allowed, inside, actual, (agree _ _).symm.trans actual, rejected⟩

end ECMA.GenericFunctions
