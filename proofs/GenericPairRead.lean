import GenericPair
import GenericFunctionRead

/- A complete module of two-parameter selectors. The JS reader has no
   access to type parameter names or signatures. A cast can hide a type
   error from tsc but cannot change an observed branch or side. -/
namespace ECMA.GenericPairs
open Source
open ECMA.Assertions (Input Domain)
open ECMA.GenericFunctions (Refinement)

namespace Reader

private abbrev Names := List Nat × List Nat

-- Source.group inserts the restricted return boundary. Preserve the
-- line before a cast, and distinguish a conditional from adjacent "??".
private def clean (line : Bool) : List Nat → Bool
  | [] => true
  | 63 :: 63 :: rest => clean false rest
  | 63 :: rest => (rest.dropWhile space).head? != some 63 && clean false rest
  | 97 :: 115 :: rest => (!line || rest.head?.any wordUnit) && clean false rest
  | c :: rest => clean (space c && (line || lineEnd c)) rest

def items (text : List Nat) : Option (List Item) := do
  _root_.guard (clean false text)
  Overloads.Reader.items text

private def pair (first second : List Nat) :=
  first != second && Assertions.Reader.binding first && Assertions.Reader.binding second &&
    first != letters "as" && second != letters "as"

private def parameter (fuel : Nat) (tokens : List Item) : Option (List Nat × Domain) := do
  let .word name :: terms := tokens | none
  _root_.guard (Assertions.Reader.binding name && (Assertions.Reader.domain 1 [.word name]).isNone &&
    !["any", "intrinsic", "readonly", "infer", "keyof", "as"].any (fun n => name == letters n))
  if terms.isEmpty then return (name, .unknown)
  let .word kw :: upper := terms | none
  _root_.guard (kw == letters "extends")
  return (name, ← Assertions.Reader.domain fuel upper)

private def ty (params : Names) : Nat → List Item → Option Ty
  | 0, _ => none
  | fuel + 1, raw =>
    let atom : List Item → Option Ty := fun terms =>
      match terms with
      | [.group 40 inner] => ty params fuel inner
      | [.word id] =>
        if id == params.1 then some (.parameter .left)
        else if id == params.2 then some (.parameter .right)
        else (Assertions.Reader.domain 1 terms).map .concrete
      | _ => none
    let both := fun terms => chain (Item.atCode 38) atom Ty.inter terms
    chain (Item.atCode 124) both Ty.union raw

private def erase (params : Option Names) (fuel : Nat) (raw : List Item) :
    Option (List Item) := do
  let some names := params | return raw
  let (head, tail) := raw.span fun t => !t.named "as"
  if tail.isEmpty then return raw
  let target ← match tail.tail with
    | .word via :: .word kw :: cast => do
      _root_.guard (kw == letters "as" && (via == letters "unknown" || via == letters "any"))
      some cast
    | cast => some cast
  _root_.guard ((ty names fuel target).isSome || (target.length == 1 && target.head?.any (Item.named "any")))
  return head

private def side (vars : Names) (fuel : Nat) (raw : List Item) : Option Side := do
  let [.word key] := stripParens fuel raw | none
  if key == vars.1 then some .left else if key == vars.2 then some .right else none

private def andOp : Item → Bool | .andOp => true | _ => false
private def orOp : Item → Bool | .orOp => true | _ => false
private def equal : Item → Bool | .equal .. => true | _ => false

private def test (vars : Names) : Nat → List Item → Option Test
  | 0, _ => none
  | fuel + 1, raw =>
    let atom : List Item → Option Test := fun terms =>
      match terms with
      | [.group 40 inner] => test vars fuel inner
      | .punct 33 :: tail => do
        _root_.guard (!tail.any equal)
        return .neg (← test vars fuel tail)
      | _ => (side vars fuel terms).map Test.input <|>
          (readExpr vars.1 true fuel terms).map (Test.guard .left) <|>
          (readExpr vars.2 true fuel terms).map (Test.guard .right)
    let both := fun terms => chain andOp atom Test.both terms
    chain orOp both Test.either raw

private def answer (vars : Names) (params : Option Names) (fuel : Nat) (raw : List Item) :
    Option Body := do
  let terms := stripParens fuel (← erase params fuel (stripParens fuel raw))
  let (first, rest) := terms.span fun t => !t.atCode 63
  match rest with
  | .punct 63 :: .punct 63 :: right =>
    let a ← side vars fuel first
    let b ← side vars fuel right
    return .branch (.guard a (.missing .either)) (.output b) (.output a)
  | .punct 63 :: alternatives =>
    let (yes, .punct 58 :: no) := alternatives.span fun t => !t.atCode 58 | none
    return .branch (← test vars fuel first)
      (.output (← side vars fuel yes)) (.output (← side vars fuel no))
  | [] =>
    let (left, op) := terms.span fun t => !andOp t && !orOp t
    let a ← side vars fuel left
    match op with
    | [] => return .output a
    | .andOp :: right => return .branch (.input a) (.output (← side vars fuel right)) (.output a)
    | .orOp :: right => return .branch (.input a) (.output a) (.output (← side vars fuel right))
    | _ => none
  | _ => none

private def returned (vars : Names) (params : Option Names) (fuel : Nat) (raw : List Item) :
    Option (Body × List Item) := do
  let .word ret :: terms := raw | none
  _root_.guard (ret == letters "return")
  let (expr, .punct 59 :: rest) := terms.span fun t => !t.atCode 59 | none
  return (← answer vars params fuel expr, rest)

private def arm (vars : Names) (params : Option Names) (fuel : Nat) :
    List Item → Option (Body × List Item)
  | .group 123 group :: rest => do
    let (value, []) ← returned vars params fuel group | none
    return (value, rest)
  | raw => returned vars params fuel raw

private def body (vars : Names) (params : Option Names) (fuel : Nat) :
    Nat → List Item → Option Body
  | 0, _ => none
  | steps + 1, raw => do
    if raw.head?.any (Item.named "if") then
      let .group 40 cond :: terms := raw.tail | none
      let c ← test vars fuel cond
      let (yes, rest) ← arm vars params fuel terms
      if rest.head?.any (Item.named "else") then
        let (no, []) ← arm vars params fuel rest.tail | none
        return .branch c yes no
      return .branch c yes (← body vars params fuel steps rest)
    let (out, []) ← returned vars params fuel raw | none
    return out

private def head (raw : List Item) : Option (List Nat × List Item) := do
  let .word pub :: .word kw :: .word name :: rest := raw | none
  _root_.guard (pub == letters "export" && kw == letters "function" && Assertions.Reader.binding name)
  return (name, rest)

def typed (fuel : Nat) : Nat → List Item → Option (List Function)
  | _, [] => some []
  | 0, _ => none
  | n + 1, raw => do
    let (name, .punct 60 :: rest) ← head raw | none
    let (l, .punct 44 :: more) := rest.span fun t => !t.atCode 44 | none
    let (r, .punct 62 :: .group 40 args :: .punct 58 :: terms) :=
      more.span fun t => !t.atCode 62 | none
    let (a, da) ← parameter fuel l
    let (b, db) ← parameter fuel r
    let (.word x :: .punct 58 :: tx, .punct 44 :: .word y :: .punct 58 :: ty') :=
      args.span fun t => !t.atCode 44 | none
    _root_.guard (a != b && pair x y)
    let (result, .group 123 code :: tail) := terms.span (fun t =>
      match t with | .group 123 _ => false | _ => true) | none
    let script : Script := ⟨name, x, y, ← body (x, y) (some (a, b)) fuel (code.length + 1) code⟩
    let first : Parameter := ⟨a, da, ← GenericFunctions.Reader.ty a fuel tx⟩
    let second : Parameter := ⟨b, db, ← GenericFunctions.Reader.ty b fuel ty'⟩
    return ⟨script, first, second, ← ty (a, b) fuel result⟩ :: (← typed fuel n tail)

def plain (fuel : Nat) : Nat → List Item → Option (List Script)
  | _, [] => some []
  | 0, _ => none
  | n + 1, raw => do
    let (name, .group 40 [.word x, .punct 44, .word y] :: .group 123 code :: tail) ← head raw | none
    _root_.guard (pair x y)
    let script : Script := ⟨name, x, y, ← body (x, y) none fuel (code.length + 1) code⟩
    return script :: (← plain fuel n tail)

def source (text : List Nat) : Option File := do
  let raw ← items text
  return ⟨← typed text.length (raw.length + 1) raw⟩

def emitted (text : List Nat) : Option (List Script) := do
  let raw ← items text
  plain text.length (raw.length + 1) raw

end Reader

def accepted (scripts : List Script) :=
  !scripts.isEmpty && decide (scripts.map Script.name).Nodup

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

def invoke (code : List Script) (name : List Nat) (x y : Input) : Option Input :=
  (code.find? fun fn => fn.name == name).map (fun fn => fn.execute x y)

def Corresponds (ts js : List Nat) (f : File) :=
  readTS ts = some f ∧ readJS js = some f.scripts

def Agrees (ts js : List Nat) :=
  ∀ name x y, (readTS ts).bind (fun f => invoke f.scripts name x y) =
    (readJS js).bind (fun code => invoke code name x y)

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
  of_decide_eq_true ((Bool.and_eq_true ..).mp src.2).2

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

theorem Parsed.invoked (src : Parsed ts f) (member : fn ∈ f.functions) (x y : Input) :
    (readTS ts).bind (fun file => invoke file.scripts fn.body.name x y) = some (fn.body.execute x y) := by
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
  intro name x y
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
    (p q : Refinement) (x y : Input) (a : fn.first.Accepts p x) (b : fn.second.Accepts q y) :
    ∃ out, (readTS ts).bind (fun file => invoke file.scripts fn.body.name x y) = some out ∧
      (out = x ∨ out = y) ∧ fn.result.Accepts p q out := by
  obtain ⟨src, other, there, _, valid⟩ := ok
  obtain rfl := Option.some.inj (pos.symm.trans there)
  exact ⟨fn.body.execute x y, src.invoked (List.mem_of_getElem? pos) x y,
    fn.body.selects x y, valid p q x y a b⟩

theorem CorrectAt.returns (ok : CorrectAt ts js f i) (pos : f.functions[i]? = some fn)
    (p q : Refinement) (x y : Input) (a : fn.first.Accepts p x) (b : fn.second.Accepts q y) :
    ∃ out, (readTS ts).bind (fun file => invoke file.scripts fn.body.name x y) = some out ∧
      (readJS js).bind (fun code => invoke code fn.body.name x y) = some out ∧
      (out = x ∨ out = y) ∧ fn.result.Accepts p q out := by
  obtain ⟨out, ran, selected, typed⟩ := ok.2.2.returns pos p q x y a b
  exact ⟨out, ran, (ok.2.1 _ _ _).symm.trans ran, selected, typed⟩

theorem CounterexampleAt.replay (bad : CounterexampleAt ts js f i w)
    (pos : f.functions[i]? = some fn) :
    fn.first.Accepts w.first.inst w.first.value ∧ fn.second.Accepts w.second.inst w.second.value ∧
    (readTS ts).bind (fun file =>
      invoke file.scripts fn.body.name w.first.value w.second.value) = some w.output ∧
    (readJS js).bind (fun code =>
      invoke code fn.body.name w.first.value w.second.value) = some w.output ∧
    ¬fn.result.Accepts w.first.inst w.second.inst w.output := by
  obtain ⟨_, agree, src, other, there, _, failed⟩ := bad
  obtain rfl := Option.some.inj (pos.symm.trans there)
  obtain ⟨a, b, _, result, rejected⟩ := failed
  have actual := (src.invoked (List.mem_of_getElem? pos) w.first.value w.second.value).trans
    (congrArg some result)
  exact ⟨a, b, actual, (agree _ _ _).symm.trans actual, rejected⟩

theorem ProgramCorrect.all (ok : ProgramCorrect ts js) :
    ∃ f : File, Corresponds ts js f ∧ ∀ (i : Nat) (fn : Function), f.functions[i]? = some fn →
    ∀ p q : Refinement, ∀ x y, fn.first.Accepts p x → fn.second.Accepts q y →
      ∃ out, (readTS ts).bind (fun file => invoke file.scripts fn.body.name x y) = some out ∧
        (readJS js).bind (fun code => invoke code fn.body.name x y) = some out ∧
        (out = x ∨ out = y) ∧ fn.result.Accepts p q out := by
  obtain ⟨f, pair, same, valid⟩ := ok
  refine ⟨f, pair, fun i fn pos => ?_⟩
  have checked : CorrectAt ts js f i :=
    ⟨pair, same, pair.parsed, fn, pos, File.name_at pos, valid fn (List.mem_of_getElem? pos)⟩
  exact checked.returns pos

end ECMA.GenericPairs
