import ObjectLocalSyntax

/- Pair complete modules, including private fields and specifications.
   The JavaScript reader takes its own names and argument lists. No
   class member, assertion, or extra declaration can be skipped. -/
namespace ECMA.Objects.Locals
open Source

namespace Reader

private def fieldStart (typed : Bool) (items : List Item) : Option (Ident × Int × List Item) := do
  let .punct 35 :: .word id :: rest := items | none
  _root_.guard (Effect.Reader.binding id && id != letters "constructor")
  let .punct 61 :: raw ← annotation (typed && rest.head?.any (Item.atCode 58)) "bigint" rest | none
  let negative := raw.head?.any (Item.atCode 45)
  let .word digits :: .punct 59 :: tail := if negative then raw.drop 1 else raw | none
  _root_.guard (digits.head?.any decimalDigit)
  let n := Int.ofNat (← bigint digits)
  return (id, if negative then -n else n, tail)

private def slot (id : Ident) : List Item → Bool
  | [.word receiver, .punct 46, .punct 35, .word field] =>
    receiver == letters "this" && field == id
  | _ => false

private def returned (body : List Item) : Option (List Item) := do
  let [.word ret :: expr, []] := body.splitOnP (Item.atCode 59) | none
  _root_.guard (ret == letters "return")
  some expr

private def accessor (typed : Bool) (fuel : Nat) (className : Ident) (members : List Item)
    (e : Entry) : Option Body := do
  let (id, initial, parts) ← fieldStart typed members
  let .word getter :: .word key :: .group 40 [] :: rest := parts | none
  _root_.guard (getter == letters "get" && key == letters "value")
  let [.group 123 read, .word setter, .word property, .group 40 args, .group 123 write]
    ← annotation typed "bigint" rest | none
  _root_.guard (slot id (← returned read) && setter == letters "set" && property == key)
  let param ← parameter typed args
  let [assignment, []] := write.splitOnP (Item.atCode 59) | none
  let [target, rhs] := assignment.splitOnP (Item.atCode 61) | none
  _root_.guard (slot id target)
  let stored ← term fuel (some param) rhs
  let [[.word decl, .word obj, .punct 61, .word kw, .word ctor, .group 40 []],
      .word dst :: .punct 46 :: .word field :: .punct 61 :: argument,
      [.word ret, .word src, .punct 46, .word last], []] :=
    e.code.splitOnP (Item.atCode 59) | none
  _root_.guard (decl == letters "const" && binding obj && obj != className && some obj != e.input &&
    kw == letters "new" && ctor == className && dst == obj && field == key &&
    ret == letters "return" && src == obj && last == key)
  return .accessor ⟨className, id, initial, param, stored, obj, ← term fuel e.input argument⟩

private def method (typed child : Bool) (members : List Item) :
    Option (Option Ident × List Item) := do
  let skip := typed && child && members.head?.any (Item.named "override")
  let .word id :: .group 40 args :: rest := if skip then members.drop 1 else members | none
  _root_.guard (id == letters "value")
  let [.group 123 code] ← annotation typed "bigint" rest | none
  return (← optionalArg typed args, ← returned code)

private def inheritance (typed : Bool) (fuel : Nat) (baseName childName : Ident)
    (lower upper : List Item) (e : Entry) : Option Body := do
  let (baseInput, expression) ← method typed false lower
  let base ← term fuel baseInput expression
  let (id, initial, rest) ← fieldStart typed upper
  let (childInput, code) ← method typed true rest
  let .word parent :: .punct 46 :: .word key :: .group 40 forwarded :: .punct op :: offset :=
    code | none
  _root_.guard (parent == letters "super" && key == letters "value" && slot id offset)
  let sign ← match op with
    | 43 => some Classes.Sign.add
    | 45 => some Classes.Sign.sub
    | _ => none
  let [.word kw, .word ctor, .group 40 [], .punct 46, .word methodName, .group 40 args]
    ← returned e.code | none
  _root_.guard (kw == letters "new" && ctor == childName && methodName == key)
  let forward ← match baseInput, childInput, forwarded with
    | none, none, [] => do
      _root_.guard args.isEmpty
      some Forward.empty
    | some a, some b, [.word name] => do
      _root_.guard (b == name)
      some (Forward.argument a b (← term fuel e.input args))
    | _, _, _ => none
  return .derived ⟨baseName, childName, id, initial, base, sign, forward⟩

private def fresh (e : Entry) (id : Ident) :=
  binding id && some id != e.input && id != e.name && id != e.name ++ letters "_ensures"

private def decode (typed : Bool) (fuel : Nat) : List Item → Option (Entry × Body)
  | .word kw :: .word name :: .group 123 lower :: rest => do
    _root_.guard (kw == letters "class")
    match rest with
    | .word second :: .word child :: .word extendsWord :: .word base :: .group 123 upper :: tail =>
      let e ← entry typed fuel tail
      _root_.guard (second == kw && extendsWord == letters "extends" && base == name &&
        fresh e name && fresh e child && name != child)
      return (e, ← inheritance typed fuel name child lower upper e)
    | _ =>
      let e ← entry typed fuel rest
      _root_.guard (fresh e name)
      return (e, ← accessor typed fuel name lower e)
  | raw => do
    let e ← entry typed fuel raw
    return (e, ← ordinaryBody fuel e)

def read (typed : Bool) (text : List Nat) : Option File := do
  let (e, body) ← decode typed text.length (← items text)
  return ⟨e.name, e.input, body, e.post⟩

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

def runFile (reading : Option File) (name : Ident) (arg : Option Int) : Action Val :=
  match reading with
  | some f =>
    if name = f.name ∧ arg.isSome = f.input.isSome then f.body.invoke (arg.getD 0)
    else unsupported
  | none => unsupported

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ s, Realm s → ∀ x,
    let out := f.body.outcome (f.normalize x) s
    runFile (readTS ts) f.name (f.arg x) s = some out ∧
    runFile (readJS js) f.name (f.arg x) s = some out ∧
    Frame s out.heap ∧ out.result = .ok (.big (f.observe x).result) ∧
    f.holds (f.observe x) = true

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

theorem Corresponds.run_eq (pair : Corresponds ts js f) (name : Ident) (arg : Option Int) :
    runFile (readTS ts) name arg = runFile (readJS js) name arg := by
  rw [pair.1, pair.2]

theorem Corresponds.hidden (pair : Corresponds ts js f) {name : Ident} (ne : name ≠ f.name)
    (arg : Option Int) :
    runFile (readTS ts) name arg = unsupported ∧ runFile (readJS js) name arg = unsupported := by
  simp [runFile, pair.1, pair.2, ne]

theorem Corresponds.executed (pair : Corresponds ts js f) (s : Heap) (ok : Realm s) (x : Int) :
    let out := f.body.outcome (f.normalize x) s
    runFile (readTS ts) f.name (f.arg x) s = some out ∧
    runFile (readJS js) f.name (f.arg x) s = some out ∧ Frame s out.heap := by
  obtain ⟨ran, frame⟩ := f.body.executed (f.normalize x) s ok
  have arity : (f.arg x).isSome = f.input.isSome := by simp [File.arg]
  change f.body.invoke ((f.arg x).getD 0) s = _ at ran
  simp [runFile, pair.1, pair.2, arity, ran, frame]

theorem Corresponds.correct (pair : Corresponds ts js f) (verified : f.verify = true) :
    ProgramCorrect ts js := by
  refine ⟨f, pair, fun s ok x => ?_⟩
  obtain ⟨src, dst, frame⟩ := pair.executed s ok x
  exact ⟨src, dst, frame, rfl, f.verify_iff.mp verified x⟩

private def freshHeap : Heap := fun _ => {}

def Counterexample (ts js : List Nat) (f : File) (o : Observation) : Prop :=
  let out := f.body.outcome (f.normalize o.input) freshHeap
  runFile (readTS ts) f.name (f.arg o.input) freshHeap = some out ∧
  runFile (readJS js) f.name (f.arg o.input) freshHeap = some out ∧
  out.result = .ok (.big o.result) ∧ f.holds o = false

theorem Corresponds.exposes {o : Observation} (pair : Corresponds ts js f)
    (hit : f.counterexample = some o) : Counterexample ts js f o := by
  obtain ⟨src, dst, _⟩ := pair.executed freshHeap rfl o.input
  obtain ⟨eq, failed⟩ := File.counterexample_correct hit
  exact ⟨src, dst, congrArg (fun y : Observation => Except.ok (Val.big y.result)) eq.symm, failed⟩

theorem Corresponds.refuted {o : Observation} (pair : Corresponds ts js f)
    (hit : f.counterexample = some o) : ¬ProgramCorrect ts js := by
  rintro ⟨g, other, all⟩
  obtain rfl := Option.some.inj (pair.1.symm.trans other.1)
  have yes := (all freshHeap rfl o.input).2.2.2.2
  obtain ⟨eq, failed⟩ := File.counterexample_correct hit
  rw [← eq, failed] at yes
  contradiction

theorem program_iff : check ts js = true ↔ ProgramCorrect ts js := by
  constructor
  · intro ok
    obtain ⟨file, found, yes⟩ := (Option.any_eq_true ..).mp ok
    exact (readPair_iff.mp found).correct yes
  · rintro ⟨file, pair, all⟩
    have verified := file.verify_iff.mpr fun x => (all freshHeap rfl x).2.2.2.2
    simp [check, readPair_iff.mpr pair, verified]

end ECMA.Objects.Locals
