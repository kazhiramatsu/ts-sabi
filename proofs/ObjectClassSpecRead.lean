import ObjectClassSpec

/- A separate entry point retains the existing closed class reader.
   The only suffix allowed is one private predicate. In its extended
   signature the final three arguments are observations of the heap and
   callback log, extracted by the verifier after an actual invocation. -/
namespace ECMA.Objects.Classes.Spec
open Source

namespace Reader

-- Stop at the closing brace of the third top-level declaration. This
-- split does not grant syntax: Classes.Reader.read validates the entire
-- unmodified prefix, including the absence of strings and comments.
private def split (depth declarations : Nat) (acc : List Nat) :
    List Nat → Option (List Nat × List Nat)
  | [] => none
  | 123 :: rest => split (depth + 1) declarations (123 :: acc) rest
  | 125 :: rest =>
    if depth == 1 && declarations == 1 then some ((125 :: acc).reverse, rest)
    else if depth == 1 then split 0 (declarations - 1) (125 :: acc) rest
    else if depth == 0 then none
    else split (depth - 1) declarations (125 :: acc) rest
  | c :: rest => split depth declarations (c :: acc) rest

private def contiguous : List Nat → Bool
  | [] => true
  | c :: cs =>
    !([60,62].contains c && cs.head?.any space && (cs.dropWhile space).head? == some 61) &&
      contiguous cs

private def clean : Token → Bool
  | .word w => !numberHead w || (w.getLast? == some 110 && w.dropLast.all decimalDigit &&
      (w.head? != some 48 || w == letters "0n"))
  | .quoted raw => raw.all (fun x => 32 ≤ x && x < 127)
  | _ => true

private def parameter (typed : Bool) (name : Ident) (ty : String) : List Item → Bool
  | [.word id] => !typed && id == name
  | [.word id, .punct 58, .word kind] => typed && id == name && kind == letters ty
  | _ => false

private def signature (typed : Bool) (input : Ident) (args : List Item) : Option Bool := do
  let first :: second :: rest := args.splitOnP (Item.atCode 44) | none
  _root_.guard (input != letters "result" && parameter typed input "bigint" first &&
    parameter typed (letters "result") "bigint" second)
  if rest.isEmpty then return false
  let [base, child, trace] := rest | none
  _root_.guard (!["baseValue", "childValue", "calls"].any (fun s => letters s == input) &&
    parameter typed (letters "baseValue") "bigint" base &&
    parameter typed (letters "childValue") "bigint" child &&
    parameter typed (letters "calls") "string" trace)
  return true

private def variableName (input : Ident) (extended : Bool) (v : Ident) : Option Expr := do
  if v == input then return .input
  if v == letters "result" then return .result
  if extended && v == letters "baseValue" then return .baseValue
  if extended && v == letters "childValue" then return .childValue
  none

private def arithmetic (input : Ident) (extended : Bool) : Scalar.Expr → Option Expr
  | .var name => variableName input extended name
  | .big n => some (.literal n)
  | .grouped e => arithmetic input extended e
  | .neg e => do
    let x ← arithmetic input extended e
    match x with
    | .literal n => some (.literal (-n))
    | _ => some (.scale (-1) x)
  | .binary op left right => do
    let a ← arithmetic input extended left
    let b ← arithmetic input extended right
    match op with
    | .add => some (.add a b)
    | .sub => some (.sub a b)
    | .mul => match a, b with
      | .literal n, x | x, .literal n => some (.scale n x)
      | _, _ => none
    | _ => none
  | _ => none

-- Strict bigint comparisons use x < y iff x - y + 1 ≤ 0.
private def comparison (input : Ident) (extended : Bool) (op : Scalar.Binary)
    (l r : Scalar.Expr) : Option Clause := do
  if let (.var id, .str raw) := (l.ungroup, r.ungroup) then
    _root_.guard (extended && op == .eq && id == letters "calls")
    return .trace (String.ofList (raw.map (fun u => Char.ofNat u.toNat)))
  let a ← arithmetic input extended l
  let b ← arithmetic input extended r
  match op with
  | .eq => some (.equal (.sub a b))
  | .le => some (.atMost (.sub a b))
  | .ge => some (.atMost (.sub b a))
  | .lt => some (.atMost (.add (.sub a b) (.literal 1)))
  | .gt => some (.atMost (.add (.sub b a) (.literal 1)))
  | _ => none

private def clauses (input : Ident) (extended : Bool) : Scalar.Expr → Option (List Clause)
  | .grouped e => clauses input extended e
  | .binary .andOp l r => do
    let left ← clauses input extended l
    let right ← clauses input extended r
    return left ++ right
  | .binary op l r => do return [← comparison input extended op l r]
  | _ => none

def read (typed : Bool) (text : List Nat) : Option File := do
  let (original, suffix) ← split 0 3 [] text
  let program ← Classes.Reader.read typed original
  _root_.guard (suffix.all fun c => c < 128 && ![35,47,92,96].contains c)
  _root_.guard (contiguous suffix)
  let tokens ← lex suffix
  _root_.guard (tokens.all clean)
  let .word fn :: .word predicate :: .group 40 args :: remaining ← group [] [] tokens | none
  _root_.guard (fn == letters "function" && predicate == program.name ++ letters "_ensures" &&
    predicate != program.base && predicate != program.child)
  let extended ← signature typed program.input args
  let terms ← match typed, remaining with
    | true, [.punct 58, .word ty, .group 123 body] => do
      _root_.guard (ty == letters "boolean")
      some body
    | false, [.group 123 body] => some body
    | _, _ => none
  let .word ret :: expr := terms | none
  _root_.guard (ret == letters "return")
  let (e, [.punct 59]) ← Scalar.parse suffix.length 1 expr | none
  return ⟨program, extended, ← clauses program.input extended e⟩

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
  Classes.runFile (reading.map File.program) name x

-- A complete postcondition ties the result, both private slots and
-- projected getter/setter order to the same concrete finish record.
def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ x s,
    let out := finish f.program s x
    runFile (readTS ts) f.name x s = some out ∧ runFile (readJS js) f.name x s = some out ∧
    extract x out = some (observe f.program x) ∧ f.holds (observe f.program x) = true

variable {ts js : List Nat} {f : File}

theorem readPair_iff : readPair ts js = some f ↔ Corresponds ts js f := by
  constructor
  · intro accepted
    obtain ⟨a, source, rest⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨b, target, rest⟩ := Option.bind_eq_some_iff.mp rest
    split at rest
    · subst b
      cases rest
      exact ⟨source, target⟩
    · contradiction
  · intro pair
    simp [readPair, pair.1, pair.2]

theorem Corresponds.executed (matched : Corresponds ts js f) (x : Int) (s : Heap) :
    let out := finish f.program s x
    runFile (readTS ts) f.name x s = some out ∧ runFile (readJS js) f.name x s = some out ∧
    extract x out = some (observe f.program x) := by
  have ran := observed f.program s x
  simp [runFile, Classes.runFile, File.name, matched.1, matched.2, ran.1, ran.2]

theorem Corresponds.private_name (matched : Corresponds ts js f) {name : Ident}
    (hidden : name ≠ f.name) (x : Int) :
    runFile (readTS ts) name x = unsupported ∧ runFile (readJS js) name x = unsupported := by
  change name ≠ f.program.name at hidden
  simp [runFile, Classes.runFile, matched.1, matched.2, Ne.symm hidden]

theorem Corresponds.correct (matched : Corresponds ts js f) (ok : f.verify = true) :
    ProgramCorrect ts js := by
  refine ⟨f, matched, fun x s => ?_⟩
  obtain ⟨source, target, observed⟩ := matched.executed x s
  exact ⟨source, target, observed, f.verify_iff.mp ok x⟩

theorem Corresponds.counterexample {o : Observation} (matched : Corresponds ts js f)
    (hit : f.counterexample = some o) (s : Heap) :
    let out := finish f.program s o.input
    runFile (readTS ts) f.name o.input s = some out ∧
    runFile (readJS js) f.name o.input s = some out ∧
    extract o.input out = some o ∧ f.holds o = false := by
  obtain ⟨source, target, actual⟩ := matched.executed o.input s
  obtain ⟨eq, failed⟩ := File.counterexample_correct hit
  exact ⟨source, target, actual.trans (congrArg some eq.symm), failed⟩

theorem program_iff : check ts js = true ↔ ProgramCorrect ts js := by
  constructor
  · intro ok
    obtain ⟨file, found, yes⟩ := (Option.any_eq_true ..).mp ok
    exact (readPair_iff.mp found).correct yes
  · rintro ⟨file, pair, correct⟩
    have verified := file.verify_iff.mpr fun n => (correct n (fun _ => {})).2.2.2
    simp [check, readPair_iff.mpr pair, verified]

end ECMA.Objects.Classes.Spec
