import ObjectPrototypeSpec
import ObjectPostRead

/- Read the complete TypeScript and JavaScript module independently.
   The only exported declarations are one ordinary class with its
   static predicate and one function using the original Reflect. -/
namespace ECMA.Objects.Prototypes.Spec
open Source

namespace Reader

private def validName (id : Ident) :=
  Effect.Reader.binding id && !["Cell", "Reflect", "accepted", "repeated", "matched"].any
    (fun word => id == letters word)

private def cell : List Item → Option (List Item)
  | .word kw :: .word name :: .group 123 [.word k, .punct 63, .punct 58, .word ty,
      .punct 59] :: rest => do
    _root_.guard (kw == letters "interface" && name == letters "Cell" &&
      k == letters "value" && ty == letters "bigint")
    some rest
  | _ => none

private def body (typed : Bool) (raw : List Item) : Option (List Item × List Item) := do
  let terms ← if typed then do
      let .punct 58 :: .word ty :: terms := raw | none
      _root_.guard (ty == letters "boolean")
      some terms
    else some raw
  let .group 123 items :: rest := terms | none
  some (items, rest)

private def atom (marker param : Ident) : List Item → Option (Bool × List Item)
  | .quoted k :: .word op :: .word obj :: tail => do
    _root_.guard (k == letters "value" && op == letters "in" && obj == param)
    some (false, tail)
  | .word obj :: .word op :: .word ctor :: tail => do
    _root_.guard (obj == param && op == letters "instanceof" && ctor == marker)
    some (true, tail)
  | _ => none

private def predicate (marker param : Ident) (raw : List Item) : Option Probe := do
  let .word ret :: expr := raw | none
  _root_.guard (ret == letters "return")
  let (first, tail) ← atom marker param expr
  match tail with
  | [.punct 59] => some ⟨first, .single⟩
  | op :: more =>
    let join ← match op with
      | .andOp => some Join.both
      | .orOp => some Join.either
      | _ => none
    let (next, [.punct 59]) ← atom marker param more | none
    _root_.guard (next != first)
    some ⟨first, join⟩
  | [] => none

private def method (typed : Bool) (marker : Ident) (decl : List Item) :
    Option (Ident × Probe) := do
  let .word kw :: .word fn :: .group 40 args :: rest := decl | none
  _root_.guard (kw == letters "static" && fn == letters "accepts")
  let .word param :: _ := args | none
  _root_.guard (validName param && param != marker && Post.parameter typed param "Cell" args)
  let (code, []) ← body typed rest | none
  return (param, ← predicate marker param code)

private def parameters (typed : Bool) (marker : Ident) (args : List Item) :
    Option (Ident × Ident) := do
  let [left, right] := args.splitOnP (Item.atCode 44) | none
  let .word item :: _ := left | none
  let .word parent :: _ := right | none
  _root_.guard (validName item && item != marker && validName parent && parent != marker &&
    item != parent && Post.parameter typed item "Cell" left)
  if typed then
    let [.word _, .punct 58, .word ty, .punct 124, .word nullName] := right | none
    _root_.guard (ty == letters "Cell" && nullName == letters "null")
  else _root_.guard (right.length == 1)
  return (item, parent)

private def assignment (id owner : Ident) (method : String) : List Item → Option (List Item)
  | [.word kw, .word dst, .punct 61, .word obj, .punct 46, .word m, .group 40 params] => do
    _root_.guard (kw == letters "const" && dst == id && obj == owner && m == letters method)
    some params
  | _ => none

private def update (id : String) (item parent : Ident) (raw : List Item) : Option Unit := do
  let [.word x, .punct 44, .word p] ← assignment (letters id) (letters "Reflect")
    "setPrototypeOf" raw | none
  _root_.guard (x == item && p == parent)

private def locals (id : Ident) : Option Local :=
  if id == letters "accepted" then some .accepted
  else if id == letters "repeated" then some .repeated
  else if id == letters "matched" then some .matched
  else none

private def measures (id : Ident) : Option Measure :=
  if id == letters "same" then some .same
  else if id == letters "extensible" then some .extensible
  else if id == letters "cycle" then some .cycle
  else if id == letters "own" then some .own
  else if id == letters "inherited" then some .inherited
  else if id == letters "branded" then some .branded
  else if id == letters "result" then some .result
  else (locals id).map Measure.binding

private def formula (get : Ident → Option α) : Scalar.Expr → Option (Formula α)
  | .grouped e => formula get e
  | .var id => do return .var (← get id)
  | .bool b => some (.lit b)
  | .not e => do return .neg (← formula get e)
  | .binary .andOp l r => do return .both (← formula get l) (← formula get r)
  | .binary .orOp l r => do return .either (← formula get l) (← formula get r)
  | .binary .eq l r => do return .eq true (← formula get l) (← formula get r)
  | .binary .ne l r => do return .eq false (← formula get l) (← formula get r)
  | .branch g l r => do return .branch (← formula get g) (← formula get l) (← formula get r)
  | _ => none

private def operation (marker item parent : Ident) (fuel : Nat) (raw : List Item) :
    Option (Formula Local) := do
  let [first, again, probe, .word ret :: expr, []] := raw.splitOnP (Item.atCode 59) | none
  update "accepted" item parent first
  update "repeated" item parent again
  let [.word obj] ← assignment (letters "matched") marker "accepts" probe | none
  _root_.guard (obj == item && ret == letters "return")
  let (e, []) ← Scalar.parse fuel 1 expr | none
  formula locals e

private def fields : List String := ["same", "extensible", "cycle", "own", "inherited",
  "branded", "accepted", "repeated", "matched", "result"]

private def signature (typed : Bool) : List String → List (List Item) → Bool
  | [], [] => true
  | field :: rest, arg :: args =>
    Post.parameter typed (letters field) "boolean" arg && signature typed rest args
  | _, _ => false

private def ensures (typed : Bool) (name : Ident) (fuel : Nat) (raw : List Item) :
    Option (Formula Measure) := do
  let .word fn :: .word id :: .group 40 args :: rest := raw | none
  _root_.guard (fn == letters "function" && id == name ++ letters "_ensures")
  _root_.guard (signature typed fields (args.splitOnP (Item.atCode 44)))
  let (.word ret :: expr, []) ← body typed rest | none
  _root_.guard (ret == letters "return")
  let (e, [.punct 59]) ← Scalar.parse fuel 1 expr | none
  formula measures e

def read (typed : Bool) (text : List Nat) : Option File := do
  _root_.guard (text.all fun c => c < 128 && ![35,47,92,96].contains c)
  let tokens ← lex text
  let raw ← group [] [] tokens
  let .word pub :: .word kw :: .word marker :: .group 123 decl ::
      .word pubFn :: .word fn :: .word name :: .group 40 args :: tail ←
    if typed then cell raw else some raw | none
  _root_.guard (pub == letters "export" && kw == letters "class" && validName marker &&
    pubFn == pub && fn == letters "function" && validName name && name != marker &&
    marker != name ++ letters "_ensures")
  let (parameter, probe) ← method typed marker decl
  let (item, parent) ← parameters typed marker args
  let (code, rest) ← body typed tail
  let result ← operation marker item parent text.length code
  let post ← ensures typed name text.length rest
  return ⟨marker, name, item, parent, parameter, probe, result, post⟩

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

def runFile (reading : Option File) (name : Ident) (h : Hooks) (m : Site) (fuel : Nat)
    (x : Ref) (p : Option Ref) : Action Reply :=
  match reading with
  | some f => if name = f.name then f.invoke h m fuel x p else unsupported
  | none => unsupported

def staticCall (reading : Option File) (marker : Ident) (h : Hooks) (m : Site)
    (fuel : Nat) (x : Ref) : Action Bool :=
  match reading with
  | some f => if marker = f.marker then f.probe.call h m fuel x else unsupported
  | none => unsupported

def CorrectMethod (ts js : List Nat) (f : File) : Prop :=
  ∀ s m x fuel, Linked s m → Fits s (s x).proto fuel → ∀ h,
    ∃ has brand : Bool, (has = true ↔ HasAlong s key (some x)) ∧
    (brand = true ↔ Reach s m.cls.prototype (s x).proto) ∧
    let out : Finish Bool := ⟨s, .ok (f.probe.eval has brand), [m.event x]⟩
    staticCall (readTS ts) f.marker h m fuel x s = some out ∧
    staticCall (readJS js) f.marker h m fuel x s = some out

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ CorrectMethod ts js f ∧
    ∀ s m x p fuel, Admitted s m x p fuel →
    (∃ d, Describes s m x p fuel d) ∧ ∀ d, Describes s m x p fuel d → ∀ h,
      let out := f.outcome s m x p d
      runFile (readTS ts) f.name h m fuel x p s = some out ∧
      runFile (readJS js) f.name h m fuel x p s = some out ∧
      f.holds (f.observe d) = true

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

theorem Corresponds.static_correct (pair : Corresponds ts js f) : CorrectMethod ts js f := by
  intro s m x fuel linked path h
  obtain ⟨a, b, left, right, ran⟩ := f.probe.total h linked path
  exact ⟨a, b, left, right, by simp [staticCall, pair.1, pair.2, ran]⟩

theorem Corresponds.run_eq (pair : Corresponds ts js f) (name : Ident) (h : Hooks)
    (m : Site) (fuel : Nat) (x : Ref) (p : Option Ref) :
    runFile (readTS ts) name h m fuel x p = runFile (readJS js) name h m fuel x p := by
  rw [pair.1, pair.2]

theorem Corresponds.executed (pair : Corresponds ts js f) {s : Heap} {m : Site}
    {fuel : Nat} {x : Ref} {p : Option Ref} {d : Profile}
    (ok : Admitted s m x p fuel) (facts : Describes s m x p fuel d) (h : Hooks) :
    let out := f.outcome s m x p d
    runFile (readTS ts) f.name h m fuel x p s = some out ∧
    runFile (readJS js) f.name h m fuel x p s = some out := by
  simp [runFile, pair.1, pair.2, f.executed h ok facts]

theorem Corresponds.correct (pair : Corresponds ts js f) (verified : f.verify = true) :
    ProgramCorrect ts js := by
  refine ⟨f, pair, pair.static_correct, fun _ _ _ _ _ ok =>
    ⟨ok.described, fun d facts h => ?_⟩⟩
  obtain ⟨source, target⟩ := pair.executed ok facts h
  exact ⟨source, target, f.verify_iff.mp verified d⟩

private def noHooks : Hooks := fun _ _ _ => unsupported

def Counterexample (ts js : List Nat) (f : File) (o : Observation) : Prop :=
  let s := Witness.heap o.profile
  let p := Witness.parent o.profile.position
  let out := f.outcome s Witness.site 0 p o.profile
  runFile (readTS ts) f.name noHooks Witness.site 4 0 p s = some out ∧
  runFile (readJS js) f.name noHooks Witness.site 4 0 p s = some out ∧
  out.result = .ok o.reply ∧ f.holds o = false

theorem Corresponds.exposes {o : Observation} (pair : Corresponds ts js f)
    (hit : f.counterexample = some o) : Counterexample ts js f o := by
  obtain ⟨src, dst⟩ := pair.executed (Witness.admitted o.profile)
    (Witness.describes o.profile) noHooks
  obtain ⟨eq, failed⟩ := File.counterexample_correct hit
  exact ⟨src, dst, congrArg (fun obs : Observation => Except.ok obs.reply) eq.symm, failed⟩

theorem Corresponds.refuted {o : Observation} (pair : Corresponds ts js f)
    (hit : f.counterexample = some o) : ¬ProgramCorrect ts js := by
  rintro ⟨g, other, _, all⟩
  obtain rfl := Option.some.inj (pair.1.symm.trans other.1)
  have yes := ((all _ _ _ _ _ (Witness.admitted o.profile)).2 _
    (Witness.describes o.profile) noHooks).2.2
  obtain ⟨eq, failed⟩ := File.counterexample_correct hit
  rw [← eq, failed] at yes
  contradiction

theorem program_iff : check ts js = true ↔ ProgramCorrect ts js := by
  constructor
  · intro ok
    obtain ⟨file, found, yes⟩ := (Option.any_eq_true ..).mp ok
    exact (readPair_iff.mp found).correct yes
  · rintro ⟨file, pair, _, all⟩
    have verified := file.verify_iff.mpr fun d =>
      ((all _ _ _ _ _ (Witness.admitted d)).2 d (Witness.describes d) noHooks).2.2
    simp [check, readPair_iff.mpr pair, verified]

end ECMA.Objects.Prototypes.Spec
