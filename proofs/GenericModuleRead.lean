import GenericModule
import GenericPairRead

/- Split only grouped tokens. Quoted text and nested blocks survive the
   lexer and grouping pass intact. Every group used for a function must
   include its exported head and consume exactly one full declaration. -/
namespace ECMA.GenericModules
open Source
open ECMA.Assertions (Input)
open ECMA.GenericFunctions (Refinement)

namespace Reader

private def boundary : Item → Bool
  | .group 123 _ => true
  | _ => false

private def collect (acc : List Item) : List Item → Option (List (List Item))
  | [] => if acc.isEmpty then some [] else none
  | t :: ts =>
    if boundary t then do
      let rest ← collect [] ts
      return (t :: acc).reverse :: rest
    else collect (t :: acc) ts

private theorem complete {acc raw : List Item} {chunks : List (List Item)}
    (hit : collect acc raw = some chunks) : chunks.flatten = acc.reverse ++ raw := by
  induction raw generalizing acc chunks with
  | nil => cases acc <;> cases hit <;> rfl
  | cons t ts ih =>
    rw [collect] at hit
    split at hit
    · obtain ⟨tail, seen, done⟩ := Option.bind_eq_some_iff.mp hit
      cases done
      simp [ih seen]
    · simpa using ih hit

-- Fuel 1 here means exactly one declaration. The expression readers use
-- the full input length. A block accepted by both grammars is rejected.
def declaration (fuel : Nat) (block : List Item) : Option Function :=
  match GenericFunctions.Reader.typed fuel 1 block, GenericPairs.Reader.typed fuel 1 block with
  | some [f], none => some (.unary f)
  | none, some [f] => some (.pair f)
  | _, _ => none

def definition (fuel : Nat) (block : List Item) : Option Script :=
  match GenericFunctions.Reader.plain fuel 1 block, GenericPairs.Reader.plain fuel 1 block with
  | some [s], none => some (.unary s)
  | none, some [s] => some (.pair s)
  | _, _ => none

def readAll {α : Type} (parse : Nat → List Item → Option α) (text : List Nat) :
    Option (List α) := do
  let raw ← GenericPairs.Reader.items text
  let chunks ← collect [] raw
  chunks.mapM (parse text.length)

private theorem positions {α : Type} {parse : List Item → Option α}
    {chunks : List (List Item)} {values : List α} (ok : chunks.mapM parse = some values) :
    chunks.length = values.length ∧ ∀ i : Nat, chunks[i]?.bind parse = values[i]? := by
  induction chunks generalizing values with
  | nil =>
    cases ok
    simp
  | cons head tail ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨v, first, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨vs, next, done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    obtain ⟨length, each⟩ := ih next
    refine ⟨by simp [length], ?_⟩
    rintro (_ | i)
    · exact first
    · exact each i

-- The source text has one complete lexing and grouping derivation.
-- Its declaration blocks concatenate to the whole grouped stream and
-- the block at every index produces the corresponding result.
def Covered {α : Type} (parse : Nat → List Item → Option α) (text : List Nat)
    (values : List α) : Prop :=
  ∃ tokens raw, ∃ chunks : List (List Item), lex text = some tokens ∧ group [] [] tokens = some raw ∧
    GenericPairs.Reader.items text = some raw ∧ chunks.flatten = raw ∧
    chunks.length = values.length ∧
    ∀ i : Nat, chunks[i]?.bind (parse text.length) = values[i]?

theorem covered {α : Type} {parse : Nat → List Item → Option α} {text : List Nat}
    {values : List α} (ok : readAll parse text = some values) : Covered parse text values := by
  obtain ⟨raw, read, rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨chunks, consumed, results⟩ := Option.bind_eq_some_iff.mp rest
  have lexed := read
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp lexed
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨tokens, scan, grouped⟩ := Option.bind_eq_some_iff.mp rest
  exact ⟨tokens, raw, chunks, scan, grouped, read, complete consumed, positions results⟩

def source (text : List Nat) := (readAll declaration text).map File.mk
def emitted (text : List Nat) := readAll definition text

end Reader

def Script.closed : Script → Bool
  | .unary s => GenericFunctions.pureBody s.body
  | .pair _ => true

def accepted (code : List Script) :=
  decide (code.map Script.name).Nodup && code.all Script.closed &&
    (code.map Script.arity).contains 1 && (code.map Script.arity).contains 2

private theorem accepted_iff {code : List Script} :
    accepted code = true ↔ (code.map Script.name).Nodup ∧
      (∀ s ∈ code, s.closed = true) ∧ 1 ∈ code.map Script.arity ∧ 2 ∈ code.map Script.arity := by
  simp only [accepted, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem, and_assoc]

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

def invoke (code : List Script) (name : List Nat) (args : List Input) : Option Input :=
  (code.find? fun fn => fn.name == name).map (fun fn => fn.execute args)

def Corresponds (ts js : List Nat) (f : File) :=
  readTS ts = some f ∧ readJS js = some f.scripts

def Agrees (ts js : List Nat) :=
  ∀ name args, (readTS ts).bind (fun f => invoke f.scripts name args) =
    (readJS js).bind (fun code => invoke code name args)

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
  (accepted_iff.mp src.2).1

theorem Parsed.mixed (src : Parsed ts f) : 1 ∈ f.arities ∧ 2 ∈ f.arities :=
  (accepted_iff.mp src.2).2.2

theorem Parsed.covered (src : Parsed ts f) : Reader.Covered Reader.declaration ts f.functions := by
  obtain ⟨values, read, rfl⟩ := Option.map_eq_some_iff.mp src.1
  exact Reader.covered read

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

theorem Parsed.invoked (src : Parsed ts f) (member : fn ∈ f.functions) (args : List Input) :
    (readTS ts).bind (fun file => invoke file.scripts fn.body.name args) = some (fn.body.execute args) := by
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
  intro name args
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

theorem Corresponds.covered (pair : Corresponds ts js f) :
    Reader.Covered Reader.declaration ts f.functions ∧
    Reader.Covered Reader.definition js f.scripts := by
  obtain ⟨hit, _⟩ := Option.filter_eq_some_iff.mp pair.2
  exact ⟨pair.parsed.covered, Reader.covered hit⟩

-- Both complete files have a block at the same declaration index.
-- The JS definition is read without the source arity or parameter names.
theorem Corresponds.blocks (pair : Corresponds ts js f) (pos : f.functions[i]? = some fn) :
    ∃ left right, Reader.declaration ts.length left = some fn ∧
      Reader.definition js.length right = some fn.body := by
  obtain ⟨⟨_, _, a, _, _, _, _, _, src⟩, ⟨_, _, b, _, _, _, _, _, out⟩⟩ := pair.covered
  have loc : f.scripts[i]? = some fn.body := by simp [File.scripts, pos]
  obtain ⟨left, _, parsed⟩ := Option.bind_eq_some_iff.mp ((src i).trans pos)
  obtain ⟨right, _, emitted⟩ := Option.bind_eq_some_iff.mp ((out i).trans loc)
  exact ⟨left, right, parsed, emitted⟩

theorem TypeCorrectAt.returns (ok : TypeCorrectAt ts f i) (pos : f.functions[i]? = some fn)
    (p q : Refinement) (args : List Input) (typed : fn.Accepts p q args) :
    ∃ out, (readTS ts).bind (fun file => invoke file.scripts fn.body.name args) = some out ∧
      fn.Returns p q out := by
  obtain ⟨src, other, there, _, valid⟩ := ok
  obtain rfl := Option.some.inj (pos.symm.trans there)
  exact ⟨fn.body.execute args, src.invoked (List.mem_of_getElem? pos) args, valid p q args typed⟩

theorem CorrectAt.returns (ok : CorrectAt ts js f i) (pos : f.functions[i]? = some fn)
    (p q : Refinement) (args : List Input) (typed : fn.Accepts p q args) :
    ∃ out, (readTS ts).bind (fun file => invoke file.scripts fn.body.name args) = some out ∧
      (readJS js).bind (fun code => invoke code fn.body.name args) = some out ∧
      fn.Returns p q out := by
  obtain ⟨out, ran, holds⟩ := ok.2.2.returns pos p q args typed
  exact ⟨out, ran, (ok.2.1 _ _).symm.trans ran, holds⟩

theorem CounterexampleAt.replay (bad : CounterexampleAt ts js f i w)
    (pos : f.functions[i]? = some fn) :
    fn.Accepts w.left w.right w.inputs ∧
    (readTS ts).bind (fun file => invoke file.scripts fn.body.name w.inputs) = some w.output ∧
    (readJS js).bind (fun code => invoke code fn.body.name w.inputs) = some w.output ∧
    ¬fn.Returns w.left w.right w.output := by
  obtain ⟨_, agree, src, other, there, _, failed⟩ := bad
  obtain rfl := Option.some.inj (pos.symm.trans there)
  obtain ⟨typed, value, rejected⟩ := failed
  have actual := (src.invoked (List.mem_of_getElem? pos) w.inputs).trans (congrArg some value)
  exact ⟨typed, actual, (agree _ _).symm.trans actual, rejected⟩

theorem ProgramCorrect.all (ok : ProgramCorrect ts js) :
    ∃ f : File, Corresponds ts js f ∧ ∀ (i : Nat) (fn : Function), f.functions[i]? = some fn →
      ∀ p q : Refinement, ∀ args, fn.Accepts p q args →
        ∃ out, (readTS ts).bind (fun file => invoke file.scripts fn.body.name args) = some out ∧
          (readJS js).bind (fun code => invoke code fn.body.name args) = some out ∧
          fn.Returns p q out := by
  obtain ⟨f, pair, same, valid⟩ := ok
  refine ⟨f, pair, fun i fn pos => ?_⟩
  have checked : CorrectAt ts js f i :=
    ⟨pair, same, pair.parsed, fn, pos, File.name_at pos, valid fn (List.mem_of_getElem? pos)⟩
  exact checked.returns pos

end ECMA.GenericModules
