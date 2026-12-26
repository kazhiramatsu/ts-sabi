import ObjectFluent
import ObjectLocalSyntax

/- The two readers consume their own tokens. The TypeScript version
   requires polymorphic this on both chainable methods. The JavaScript
   version has no annotations. Empty class elements may occur between
   declarations, never in place of the terminator of a field or write. -/
namespace ECMA.Objects.Fluent
open Source

namespace Reader
open Locals.Reader (binding parameter annotation scalar arithmetic entry)

private def tight : List Nat → Bool
  | [] => true
  | c :: rest =>
    !(c == 43 && rest.head?.any space && (rest.dropWhile space).head? == some 61) && tight rest

def skipEmpty (body : List Item) := body.dropWhile (Item.atCode 59)

theorem empty_elements (count : Nat) (body : List Item) :
    skipEmpty (List.replicate count (.punct 59) ++ body) = skipEmpty body := by
  induction count with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    exact ih

private def literal (fuel : Nat) (items : List Item) : Option Int := do
  let .lit v ← arithmetic {} (← scalar fuel items) | none
  return v

private def privateField (typed : Bool) (fuel : Nat) (raw : List Item) :
    Option (Int × List Item) := do
  let .punct 35 :: .word name :: rest := skipEmpty raw | none
  _root_.guard (name == letters "n")
  let declared ← if rest.head?.any (Item.atCode 58) then do
    _root_.guard typed
    annotation true "bigint" rest
  else some rest
  let .punct 61 :: expr := declared | none
  let (initial, .punct 59 :: tail) := expr.span (fun item => !item.atCode 59) | none
  return (← literal fuel initial, tail)

private def method (typed : Bool) (expected : String) (raw : List Item) :
    Option (Ident × List Item × List Item) := do
  let .word name :: .group 40 args :: tail := skipEmpty raw | none
  _root_.guard (name == letters expected)
  let arg ← parameter typed args
  let .group 123 body :: more ← annotation typed "this" tail | none
  return (arg, body, more)

private def parentClass (typed : Bool) (fuel : Nat) (raw : List Item) :
    Option (Int × Ident) := do
  let (initial, rest) ← privateField typed fuel raw
  let (arg, add, tail) ← method typed "add" rest
  let [.word owner, .punct 46, .punct 35, .word field, .punct 43, .punct 61,
    .word v, .punct 59, .word ret, .word self, .punct 59] := add | none
  _root_.guard (owner == letters "this" && field == letters "n" && v == arg &&
    ret == letters "return" && self == owner)
  let .word get :: .word key :: .group 40 [] :: next := skipEmpty tail | none
  _root_.guard (get == letters "get" && key == letters "value")
  let .group 123 [.word ret2, .word obj, .punct 46, .punct 35, .word n, .punct 59] :: done
    ← annotation typed "bigint" next | none
  _root_.guard (ret2 == ret && obj == owner && n == field && (skipEmpty done).isEmpty)
  return (initial, arg)

private def childClass (typed : Bool) (raw : List Item) : Option Ident := do
  let (arg, body, rest) ← method typed "twice" raw
  let [.word ret, .word self, .punct 46, .word first, .group 40 [.word a],
    .punct 46, .word second, .group 40 [.word b], .punct 59] := body | none
  _root_.guard (ret == letters "return" && self == letters "this" &&
    first == letters "add" && second == first && a == arg && b == arg &&
    (skipEmpty rest).isEmpty)
  return arg

private def chain (fuel : Nat) (input item : Ident) : List Item → Option (List Step)
  | [] => some []
  | .punct 46 :: .word name :: .group 40 arg :: tail => do
    let operation ← if name == letters "add" then some Method.add
      else if name == letters "twice" then some Method.twice else none
    let actual ← arithmetic {input := some input, target := some item} (← scalar fuel arg)
    return ⟨operation, actual⟩ :: (← chain fuel input item tail)
  | _ => none

private def readResult (fuel : Nat) (item alias : Ident) (raw : List Item) :
    Option (Option Int) := do
  match raw with
  | [.word ret, .word obj, .punct 46, .word key] =>
    _root_.guard (ret == letters "return" && obj == alias && key == letters "value")
    return none
  | .word ret :: .word obj :: .equal true true :: .word original :: .punct 63 ::
      .word final :: .punct 46 :: .word key :: .punct 58 :: fallback =>
    _root_.guard (ret == letters "return" && obj == alias && original == item &&
      final == alias && key == letters "value")
    return some (← literal fuel fallback)
  | _ => none

private def commands (fuel : Nat) (input child : Ident) (body : List Item) :
    Option (Ident × Option Ident × List Step × Option Int) := do
  let [.word kw, .word item, .punct 61, .word ctor, .word cls, .group 40 []] :: tail :=
    body.splitOnP (Item.atCode 59) | none
  _root_.guard (kw == letters "const" && ctor == letters "new" && cls == child &&
    binding item && item != input && input != child && item != child)
  match tail with
  | [.word ret :: .word self :: rest, []] =>
    _root_.guard (ret == letters "return" && self == item)
    let .word key :: .punct 46 :: calls := rest.reverse | none
    _root_.guard (key == letters "value")
    return (item, none, ← chain fuel input item calls.reverse, none)
  | [.word decl :: .word alias :: .punct 61 :: .word self :: calls, result, []] =>
    _root_.guard (decl == kw && self == item && binding alias && alias != input &&
      alias != item && alias != child)
    return (item, some alias, ← chain fuel input item calls, ← readResult fuel item alias result)
  | _ => none

def read (typed : Bool) (text : List Nat) : Option File := do
  _root_.guard (tight text)
  let .word kw :: .word parent :: .group 123 baseBody :: .word kw2 :: .word child ::
    .word extends_ :: .word base :: .group 123 childBody :: rest ← Locals.Reader.items text | none
  _root_.guard (kw == letters "class" && kw2 == kw && binding parent && binding child &&
    parent != child && extends_ == letters "extends" && base == parent)
  let (initial, baseArg) ← parentClass typed text.length baseBody
  let childArg ← childClass typed childBody
  let main ← entry typed text.length rest
  let some input := main.input | none
  _root_.guard (![parent, child].contains main.name &&
    ![parent, child].contains (main.name ++ letters "_ensures"))
  let (item, alias, steps, otherwise) ← commands text.length input child main.code
  return ⟨main.name, input, parent, child, baseArg, childArg, item, alias,
    ⟨initial, steps, otherwise⟩, main.post⟩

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

def runFile (reading : Option File) (name : Ident) (x : Int) : Action Val :=
  match reading with
  | none => unsupported
  | some f => if name = f.name then f.program.invoke x else unsupported

def Executed (ts js : List Nat) (f : File) (x : Int) : Prop :=
  ∀ s, let out := f.program.finish s x
    runFile (readTS ts) f.name x s = some out ∧ runFile (readJS js) f.name x s = some out ∧
    out.result = .ok (.big (f.observe x).result) ∧
    privateFind out.heap receiver brand = some (.field (.big (f.observe x).result)) ∧
    (out.heap receiver).proto = some derivedRefs.prototype ∧
    (∀ r, r ∉ [2,3,4,5,10] → out.heap r = s r) ∧
    ∀ before after, f.program.steps = before ++ after →
      let mid := state s (finalValue x f.program.initial before)
      run x (.ref receiver) before (state s f.program.initial) =
        some ⟨mid, .ok (.ref receiver), history x f.program.initial before⟩ ∧
      (mid receiver).proto = some derivedRefs.prototype ∧
      (mid derivedRefs.prototype).proto = some baseRefs.prototype

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ x, Executed ts js f x ∧ f.holds (f.observe x) = true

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

theorem Corresponds.run_eq (pair : Corresponds ts js f) (name : Ident) (x : Int) :
    runFile (readTS ts) name x = runFile (readJS js) name x := by
  rw [pair.1, pair.2]

theorem Corresponds.private_name (pair : Corresponds ts js f) {name : Ident}
    (hidden : name ≠ f.name) (x : Int) :
    runFile (readTS ts) name x = unsupported ∧ runFile (readJS js) name x = unsupported := by
  simp [runFile, pair.1, pair.2, hidden]

theorem Corresponds.executed (pair : Corresponds ts js f) (x : Int) : Executed ts js f x := by
  intro s
  dsimp only
  rw [f.observation x]
  obtain ⟨privateField, prototype⟩ := f.program.final_private s x
  refine ⟨?_, ?_, rfl, privateField, prototype, f.program.frame s x, ?_⟩
  · simp [runFile, pair.1, Program.executed]
  · simp [runFile, pair.2, Program.executed]
  · intro before after _
    obtain ⟨ran, derived, parent, _⟩ := preserves_this x f.program.initial before after s
    exact ⟨ran, derived, parent⟩

theorem Corresponds.correct (pair : Corresponds ts js f) (verified : f.verify = true) :
    ProgramCorrect ts js :=
  ⟨f, pair, fun x => ⟨pair.executed x, f.verify_iff.mp verified x⟩⟩

def Counterexample (ts js : List Nat) (f : File) (o : Observation) : Prop :=
  ∀ s, ∃ out, runFile (readTS ts) f.name o.input s = some out ∧
    runFile (readJS js) f.name o.input s = some out ∧
    out.result = .ok (.big o.result) ∧ f.holds o = false

theorem Corresponds.exposes {o : Observation} (pair : Corresponds ts js f)
    (hit : f.counterexample = some o) : Counterexample ts js f o := by
  intro s
  obtain ⟨src, dst, got, _⟩ := pair.executed o.input s
  obtain ⟨eq, failed⟩ := File.counterexample_correct hit
  rw [← eq] at got
  exact ⟨_, src, dst, got, failed⟩

theorem Corresponds.refuted {o : Observation} (pair : Corresponds ts js f)
    (hit : f.counterexample = some o) : ¬ProgramCorrect ts js := by
  rintro ⟨g, other, all⟩
  obtain rfl := Option.some.inj (pair.1.symm.trans other.1)
  have yes := (all o.input).2
  obtain ⟨eq, failed⟩ := File.counterexample_correct hit
  rw [← eq, failed] at yes
  contradiction

theorem program_iff : check ts js = true ↔ ProgramCorrect ts js := by
  constructor
  · intro ok
    obtain ⟨file, found, yes⟩ := (Option.any_eq_true ..).mp ok
    exact (readPair_iff.mp found).correct yes
  · rintro ⟨file, pair, all⟩
    have yes := file.verify_iff.mpr (fun x => (all x).2)
    simp [check, readPair_iff.mpr pair, yes]

end ECMA.Objects.Fluent
