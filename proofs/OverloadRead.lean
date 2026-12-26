import Overload
import AssertionsRead

/- One contiguous list of exported overload signatures and one typed
   implementation. The emitted module contains just a single function.
   The two readers consume the entire input independently. -/
namespace ECMA.Overloads
open Source

namespace Reader

private def binding := Assertions.Reader.binding

def items (text : List Nat) : Option (List Item) := do
  _root_.guard (text.all fun c => c < 128 && ![35,47,92,96].contains c)
  group [] [] (← lex text)

private def integer (word : List Nat) : Option Int := do
  let digits := word.dropLast
  _root_.guard (word.getLast? == some 110 && !digits.isEmpty && digits.all decimalDigit &&
    (digits == [48] || digits.head? != some 48))
  return Int.ofNat (digits.foldl (fun n d => 10*n + (d-48)) 0)

private def constant (input id : List Nat) : Option Returned :=
  if id == input then some .argument
  else if id == letters "true" then some (.bool true)
  else if id == letters "false" then some (.bool false)
  else if id == letters "null" then some .null
  else if id == letters "undefined" then some .undef
  else if id == [48] then some .zero
  else if id == [49] then some .one
  else (integer id).map .big

def answer (input : List Nat) (fuel : Nat) (terms : List Item) : Option Answer := do
  match stripParens fuel terms with
  | [.word id] => return .literal (← constant input id)
  | [.quoted text] => return .literal (.text (← decode text))
  | [.punct 45, .word n] => return .literal (.big (-(← integer n)))
  | [.word keyword, .word id] => do
    _root_.guard (keyword == letters "typeof" && id == input)
    return .typeof
  | [.punct 33, .word id] =>
    if id == input then return .truth true
    else return .predicate (← readExpr input true fuel terms)
  | [.punct 33, .punct 33, .word id] =>
    if id == input then return .truth false
    else return .predicate (← readExpr input true fuel terms)
  | _ => return .predicate (← readExpr input true fuel terms)

private def returned (input : List Nat) (fuel : Nat) (raw : List Item) :
    Option (Body × List Item) := do
  let .word ret :: terms := raw | none
  _root_.guard (ret == letters "return")
  let (expr, .punct 59 :: rest) := terms.span fun t => !t.atCode 59 | none
  return (.output (← answer input fuel expr), rest)

private def arm (input : List Nat) (fuel : Nat) : List Item → Option (Body × List Item)
  | .group 123 block :: rest => do
    let (b, []) ← returned input fuel block | none
    return (b, rest)
  | raw => returned input fuel raw

private def closed : Assertions.Condition → Bool
  | .call => false
  | .neg c => closed c
  | .both l r | .either l r => closed l && closed r
  | .input | .test _ => true

def body (input : List Nat) (fuel : Nat) : Nat → List Item → Option Body
  | 0, _ => none
  | left + 1, .word kw :: .group 40 test :: tail => do
    if kw == letters "if" then
      let cond ← Assertions.Reader.condition ⟨input, none⟩ fuel test
      _root_.guard (closed cond)
      let (yes, rest) ← arm input fuel tail
      if rest.head?.any (Item.named "else") then
        let (no, []) ← arm input fuel rest.tail | none
        return .branch cond yes no
      return .branch cond yes (← body input fuel left rest)
    let (value, []) ← returned input fuel (.word kw :: .group 40 test :: tail) | none
    return value
  | _ + 1, raw => do
    let (value, []) ← returned input fuel raw | none
    return value

private def head (raw : List Item) : Option (List Nat × List Nat × List Item × List Item) := do
  let .word exported :: .word fn :: .word name :: .group 40 (.word input :: args) :: rest := raw
    | none
  _root_.guard (exported == letters "export" && fn == letters "function" &&
    binding name && binding input)
  return (name, input, args, rest)

private def boundary : Item → Bool
  | .group 123 _ | .punct 59 => true
  | _ => false

def signatures (fuel : Nat) : Nat → List Item → Option File
  | 0, _ => none
  | left + 1, raw => do
    let (name, input, .punct 58 :: types, .punct 58 :: after) ← head raw | none
    let (result, rest) := after.span fun t => !boundary t
    let sig : Signature := ⟨← Assertions.Reader.domain fuel types, ← Assertions.Reader.domain fuel result⟩
    match rest with
    | .punct 59 :: rest => do
      let f ← signatures fuel left rest
      _root_.guard (name == f.script.name)
      return {f with overloads := sig :: f.overloads}
    | [.group 123 block] =>
      return ⟨⟨name, input, ← body input fuel (block.length + 1) block⟩, [], sig⟩
    | _ => none

def source (text : List Nat) : Option File := do
  let raw ← items text
  signatures text.length (raw.length + 1) raw

def emitted (text : List Nat) : Option Script := do
  let (name, input, [], [.group 123 block]) ← head (← items text) | none
  return ⟨name, input, ← body input text.length (block.length + 1) block⟩

end Reader

def readTS (text : List Nat) : Option File := (Reader.source text).filter File.wellFormed
def readJS := Reader.emitted

def readPair (ts js : List Nat) : Option File := do
  let f ← readTS ts
  let p ← readJS js
  if f.script = p then some f else none

def check (ts js : List Nat) := (readPair ts js).any File.verify

def Corresponds (ts js : List Nat) (f : File) :=
  readTS ts = some f ∧ readJS js = some f.script

def Agrees (ts js : List Nat) (f : File) :=
  ∀ key v, (readTS ts).bind (fun source => source.script.invoke key v) = f.script.invoke key v ∧
    (readJS js).bind (fun emitted => emitted.invoke key v) = f.script.invoke key v

def CorrectAt (ts js : List Nat) (f : File) (index : Nat) :=
  Corresponds ts js f ∧ Agrees ts js f ∧
    ∃ s, f.clauses[index]? = some s ∧ f.names[index]? = some (f.label index) ∧ s.Valid f.script

def ProgramCorrect (ts js : List Nat) :=
  ∃ f, Corresponds ts js f ∧ Agrees ts js f ∧ f.Admissible ∧ f.Valid

def CounterexampleAt (ts js : List Nat) (f : File) (index : Nat) (w : Witness) :=
  Corresponds ts js f ∧ Agrees ts js f ∧
    ∃ s, f.clauses[index]? = some s ∧ f.names[index]? = some (f.label index) ∧
      s.Reproduces f.script w

variable {ts js : List Nat} {f g : File} {i : Nat} {w : Witness}

theorem readPair_iff : readPair ts js = some f ↔ Corresponds ts js f := by
  constructor
  · intro accepted
    obtain ⟨file, src, rest⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨emitted, actual, ok⟩ := Option.bind_eq_some_iff.mp rest
    split at ok
    · cases ok
      subst emitted
      exact ⟨src, actual⟩
    · contradiction
  · intro paired
    simp [readPair, paired.1, paired.2]

theorem Corresponds.same (pair : Corresponds ts js f) (other : Corresponds ts js g) : f = g :=
  Option.some.inj (pair.1.symm.trans other.1)

theorem Corresponds.agrees (pair : Corresponds ts js f) : Agrees ts js f := by
  intro key v
  simp [pair.1, pair.2]

theorem Corresponds.admissible (pair : Corresponds ts js f) : f.Admissible := by
  apply f.wellFormed_iff.mp
  have src := pair.1
  simp only [readTS, Option.filter_eq_some_iff] at src
  exact src.2

theorem Corresponds.correctAt (pair : Corresponds ts js f)
    (ok : f.verdicts[i]? = some none) : CorrectAt ts js f i := by
  obtain ⟨s, pos, good⟩ := File.verdict_at.mp ok
  exact ⟨pair, pair.agrees, s, pos, File.name_at pos, (s.verdict_iff _).mp good⟩

theorem Corresponds.exposesAt (pair : Corresponds ts js f)
    (hit : f.verdicts[i]? = some (some w)) : CounterexampleAt ts js f i w := by
  obtain ⟨s, pos, bad⟩ := File.verdict_at.mp hit
  exact ⟨pair, pair.agrees, s, pos, File.name_at pos, Signature.reproduces bad⟩

theorem CounterexampleAt.replay (bad : CounterexampleAt ts js f i w) :
    (readTS ts).bind (fun a => a.script.invoke f.script.name w.input.value) =
      some (w.returned.value w.input.value) ∧
    (readJS js).bind (fun p => p.invoke f.script.name w.input.value) =
      some (w.returned.value w.input.value) := by
  obtain ⟨_, agree, _, _, _, _, _, actual, _⟩ := bad
  obtain ⟨left, right⟩ := agree f.script.name w.input.value
  rw [left, right]
  simp [Script.invoke, actual]

theorem Corresponds.refutedAt (pair : Corresponds ts js f)
    (hit : f.verdicts[i]? = some (some w)) : ¬ CorrectAt ts js f i := by
  obtain ⟨_, _, s, here, _, bad⟩ := pair.exposesAt hit
  rintro ⟨_, _, t, there, _, valid⟩
  obtain rfl := Option.some.inj (here.symm.trans there)
  exact bad.refutes valid

theorem Corresponds.refutedProgram (pair : Corresponds ts js f)
    (hit : f.verdicts[i]? = some (some w)) : ¬ProgramCorrect ts js := by
  rintro ⟨file, other, _, _, valid⟩
  obtain rfl := pair.same other
  obtain ⟨_, _, s, pos, _, bad⟩ := pair.exposesAt hit
  exact bad.refutes (valid s (List.mem_of_getElem? pos))

theorem Corresponds.allProved (pair : Corresponds ts js f)
    (ok : f.verdicts.all Option.isNone = true) : ProgramCorrect ts js :=
  ⟨f, pair, pair.agrees, pair.admissible, f.verify_iff.mp ok⟩

theorem program_iff : check ts js = true ↔ ProgramCorrect ts js := by
  constructor
  · intro ok
    obtain ⟨file, found, valid⟩ := (Option.any_eq_true ..).mp ok
    exact (readPair_iff.mp found).allProved valid
  · rintro ⟨file, pair, _, _, valid⟩
    exact (Option.any_eq_true ..).mpr ⟨file, readPair_iff.mpr pair, file.verify_iff.mpr valid⟩

-- A caller can use any declared overload whose input type it meets.
-- The result is the same for both readers and for all such declarations.
theorem Corresponds.public_result (pair : Corresponds ts js f)
    (ok : ProgramCorrect ts js) (v : Assertions.Input) (inside : f.exposed v) :
    ∃ u, (readTS ts).bind (fun a => a.script.invoke f.script.name v) = some u ∧
      (readJS js).bind (fun p => p.invoke f.script.name v) = some u ∧
      f.implementation.result.Accepts u ∧
      ∀ s ∈ f.overloads, s.argument.Accepts v → s.result.Accepts u := by
  obtain ⟨g, other, _, shape, valid⟩ := ok
  obtain rfl := pair.same other
  have accepts := File.admits shape inside
  obtain ⟨left, right⟩ := pair.agrees f.script.name v
  refine ⟨f.script.execute v, ?_, ?_, File.implementation_valid valid v accepts,
    fun s m => File.overload_valid valid m v⟩
  · exact left.trans (by simp [Script.invoke])
  · exact right.trans (by simp [Script.invoke])

end ECMA.Overloads
