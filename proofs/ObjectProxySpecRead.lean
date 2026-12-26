import ObjectProxySpec
import ObjectPostRead

/- The source predicate receives the before and after values, a
   bigint result or undefined on TypeError, descriptor flags and the
   sequence of trap names. These arguments are verifier observations,
   not additional arguments to the exported function. -/
namespace ECMA.Objects.Proxy.SourceProgram.Spec
open Source

namespace Reader

private def resultParam (typed : Bool) : List Item → Bool
  | [.word name] => !typed && name == letters "result"
  | [.word name, .punct 58, .word value, .punct 124, .word undef] =>
    typed && name == letters "result" && value == letters "bigint" && undef == letters "undefined"
  | _ => false

private def signature (typed : Bool) : List (List Item) → Bool
  | [before, delta, after, result, frozen, writable, calls] =>
    Post.parameter typed (letters "before") "Cell" before &&
    Post.parameter typed (letters "delta") "bigint" delta &&
    Post.parameter typed (letters "after") "Cell" after &&
    resultParam typed result &&
    Post.parameter typed (letters "frozenX") "boolean" frozen &&
    Post.parameter typed (letters "writableY") "boolean" writable &&
    Post.parameter typed (letters "calls") "string" calls
  | _ => false

private inductive Term where
  | beforeX | beforeY | afterX | afterY | result | delta | zero | undef
  | shift (op : Change)
  | calls | log (both : Bool)

private def term : Scalar.Expr → Option Term
  | .big 0 => some .zero
  | .var id => do
    if id == letters "delta" then return .delta
    if id == letters "result" then return .result
    if id == letters "undefined" then return .undef
    if id == letters "calls" then return .calls
    none
  | .str units => do
    let text := units.map UInt16.toNat
    if text == letters "set" then return .log false
    if text == letters "set,get" then return .log true
    none
  | .field (.var obj) key => do
    if obj == letters "before" && key == letters "x" then return .beforeX
    if obj == letters "before" && key == letters "y" then return .beforeY
    if obj == letters "after" && key == letters "x" then return .afterX
    if obj == letters "after" && key == letters "y" then return .afterY
    none
  | .grouped e => term e
  | .binary op a b => do
    let .beforeY ← term a | none
    let .delta ← term b | none
    match op with
    | .add => some (.shift .add)
    | .sub => some (.shift .sub)
    | _ => none
  | _ => none

private def equal (op : Change) : Term → Term → Option Atom
  | .delta, .zero => some .zero
  | .delta, .beforeX => some .setSame
  | .shift sign, .beforeX => if op == sign then some .getSame else none
  | .afterX, .beforeX => some .xKept
  | .afterY, .beforeY => some .yKept
  | .afterY, .shift sign => some (.yChanged sign)
  | .result, .undef => some .missing
  | .result, .afterX => some .returnsX
  | .result, .afterY => some .returnsY
  | .calls, .log both => some (.log both)
  | _, _ => none

private def formula (op : Change) : Scalar.Expr → Option Predicate
  | .grouped e => formula op e
  | .var id => do
    if id == letters "writableY" then return .atom .writableY
    if id == letters "frozenX" then return .atom .frozenX
    none
  | .bool b => some (.atom (.constant b))
  | .not e => do return .neg (← formula op e)
  | .binary .andOp l r => do return .conj (← formula op l) (← formula op r)
  | .binary .orOp l r => do return .disj (← formula op l) (← formula op r)
  | .branch g y n => do return .branch (← formula op g) (← formula op y) (← formula op n)
  | .binary kind l r => do
    _root_.guard (kind == .eq || kind == .ne)
    let a ← term l
    let b ← term r
    let atom ← equal op a b <|> equal op b a
    return if kind == .eq then .atom atom else .neg (.atom atom)
  | _ => none

private def change : Expr → Option Change
  | .binary .add .y .input => some .add
  | .binary .sub .y .input => some .sub
  | _ => none

private def test : Verdict → Option Test
  | .constant ok => some (.constant ok)
  | .compare eq .input (.literal 0) => some (.zero eq)
  | _ => none

def read (typed : Bool) (text : List Nat) : Option File := do
  let (original, suffix) ← Post.split typed text
  let p ← SourceProgram.Reader.read typed original
  let op ← change p.setter.write
  let verdict ← test p.setter.verdict
  let (args, expr) ← Post.read typed p.name suffix
  _root_.guard (signature typed args)
  let post ← formula op expr
  if hg : p.getter.value = .y then
    if hs : p.setter.write = op.expression then
      if ht : p.setter.verdict = verdict.verdict then return ⟨p, op, verdict, post, hg, hs, ht⟩
  none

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

def runFile (reading : Option File) (name : Ident) (a : Places) (v : Int) : Action Val :=
  SourceProgram.runFile (reading.map File.program) name a v

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ s a c v, Admitted s a c →
    let out := f.program.outcome s a c v
    runFile (readTS ts) f.name a v s = some out ∧
    runFile (readJS js) f.name a v s = some out ∧
    extract a c v out = some (f.observe c v) ∧ f.holds (f.observe c v) = true

def places : Places := ⟨0, 1, by decide⟩

def heap (c : Cell) : Heap
  | 0 => { props := [(xKey, c.x.descriptor), (yKey, c.y.descriptor)] }
  | _ => {}

theorem admitted (c : Cell) : Admitted (heap c) places c := ⟨rfl, rfl⟩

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

theorem Corresponds.executed (matched : Corresponds ts js f) {s : Heap} {a : Places} {c : Cell}
    (ok : Admitted s a c) (v : Int) :
    let out := f.program.outcome s a c v
    runFile (readTS ts) f.name a v s = some out ∧
    runFile (readJS js) f.name a v s = some out ∧
    extract a c v out = some (f.observe c v) := by
  simp [runFile, SourceProgram.runFile, File.name, matched.1, matched.2,
    f.program.correct ok, f.observed ok]

theorem Corresponds.correct (matched : Corresponds ts js f) (ok : f.verify = true) :
    ProgramCorrect ts js := by
  refine ⟨f, matched, fun s a c v admitted => ?_⟩
  obtain ⟨source, target, actual⟩ := matched.executed admitted v
  exact ⟨source, target, actual, f.verify_iff.mp ok c v⟩

theorem Corresponds.counterexample {o : Observation} (matched : Corresponds ts js f)
    (hit : f.counterexample = some o) :
    let s := heap o.cell
    let out := f.program.outcome s places o.cell o.input
    runFile (readTS ts) f.name places o.input s = some out ∧
    runFile (readJS js) f.name places o.input s = some out ∧
    extract places o.cell o.input out = some o ∧ f.holds o = false := by
  obtain ⟨source, target, actual⟩ := matched.executed (admitted o.cell) o.input
  obtain ⟨eq, failed⟩ := File.counterexample_correct hit
  exact ⟨source, target, actual.trans (congrArg some eq.symm), failed⟩

theorem program_iff : check ts js = true ↔ ProgramCorrect ts js := by
  constructor
  · intro ok
    obtain ⟨file, found, yes⟩ := (Option.any_eq_true ..).mp ok
    exact (readPair_iff.mp found).correct yes
  · rintro ⟨file, pair, correct⟩
    have verified := file.verify_iff.mpr fun c v =>
      (correct (heap c) places c v (admitted c)).2.2.2
    simp [check, readPair_iff.mpr pair, verified]

-- Refute using any concrete descriptor layout and input. Callers can
-- avoid reducing an entire Proxy execution in the kernel. The earlier
-- execution theorem connects this observation to both original texts.
theorem Corresponds.invalid (matched : Corresponds ts js f) (c : Cell) (v : Int)
    (bad : f.holds (f.observe c v) = false) : ¬ProgramCorrect ts js := by
  rintro ⟨g, other, all⟩
  obtain rfl := Option.some.inj (matched.1.symm.trans other.1)
  have ok := (all _ _ _ v (admitted c)).2.2.2
  rw [bad] at ok
  contradiction

theorem Corresponds.refuted {o : Observation} (matched : Corresponds ts js f)
    (hit : f.counterexample = some o) : ¬ProgramCorrect ts js := by
  obtain ⟨eq, bad⟩ := File.counterexample_correct hit
  exact matched.invalid o.cell o.input (by rw [← eq, bad])

def Counterexample (ts js : List Nat) (f : File) (o : Observation) : Prop :=
    let s := heap o.cell
    let out := f.program.outcome s places o.cell o.input
    runFile (readTS ts) f.name places o.input s = some out ∧
    runFile (readJS js) f.name places o.input s = some out ∧
    extract places o.cell o.input out = some o ∧ f.holds o = false

theorem Corresponds.exposes {o : Observation} (matched : Corresponds ts js f)
    (hit : f.counterexample = some o) : Counterexample ts js f o :=
  matched.counterexample hit

end ECMA.Objects.Proxy.SourceProgram.Spec
