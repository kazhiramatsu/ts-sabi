import ObjectClass
import EffectRead

/- A closed module creates two lexical classes and exports one scalar
   operation. Both classes declare #n and a public getter/setter pair.
   The derived getter offsets super.value by the derived field. Its
   setter removes that offset before assigning through super.
   Only default constructors and side-effect-free literal field
   initializers are admitted. -/
namespace ECMA.Objects.Classes
open Source

inductive Sign where
  | add | sub
  deriving DecidableEq

def Sign.op : Sign → Scalar.Binary
  | .add => .add
  | .sub => .sub

def Sign.inverse : Sign → Sign
  | .add => .sub
  | .sub => .add

def Sign.apply : Sign → Int → Int → Int
  | .add => (· + ·)
  | .sub => (· - ·)

theorem Sign.cancel (sign : Sign) (v shift : Int) :
    sign.apply (sign.inverse.apply v shift) shift = v := by
  cases sign <;> simp [Sign.apply, Sign.inverse]

structure File where
  base : Ident
  child : Ident
  baseParam : Ident
  childParam : Ident
  lower : Int
  shift : Int
  offset : Sign
  name : Ident
  input : Ident
  instanceName : Ident
  change : Option Sign
  deriving DecidableEq

namespace Reader

-- Whitespace or a line terminator between # and n must not create a
-- private identifier. The lexer separately retains a gap after return
-- followed by a line break. Grouping inserts a semicolon in that case.
private def clean : List Nat → Bool
  | [] => true
  | 35 :: 110 :: ts => clean ts
  | n :: ts => n < 128 && ![34,35,39,47,92,96].contains n && clean ts

private def annotation (typed : Bool) (items : List Item) : Option (List Item) := do
  if !typed then return items
  let .punct 58 :: .word ty :: rest := items | none
  _root_.guard (ty == letters "bigint")
  some rest

private def parameter (typed : Bool) (items : List Item) : Option Ident := do
  let .word name :: tail := items | none
  _root_.guard (Effect.Reader.binding name)
  let [] ← annotation typed tail | none
  some name

private def field (typed : Bool) (items : List Item) : Option (Int × List Item) := do
  let .punct 35 :: .word n :: rest := items | none
  _root_.guard (n == letters "n")
  let rest ← if typed && rest.head?.any (Item.atCode 58) then annotation typed rest else some rest
  let .punct 61 :: more := rest | none
  let negate := more.head?.any (Item.atCode 45)
  let .word raw :: .punct 59 :: rest := if negate then more.drop 1 else more | none
  _root_.guard (raw == letters "0n" ||
    (raw.head?.any decimalDigit && raw.head? != some 48 && raw.dropLast.all decimalDigit))
  let v := Int.ofNat (← bigint raw)
  some (if negate then -v else v, rest)

private structure Members where
  initial : Int
  getter : List Item
  arg : Ident
  setter : List Item

private def memberStart (typed derived : Bool) (name : String) (items : List Item) :
    Option (List Item × List Item) := do
  let override := typed && derived && items.head?.any (Item.named "override")
  let .word kw :: .word prop :: .group 40 raw :: rest :=
    if override then items.drop 1 else items | none
  _root_.guard (kw == letters name && prop == letters "value")
  some (raw, rest)

private def members (typed derived : Bool) (body : List Item) : Option Members := do
  let (initial, body) ← field typed body
  let ([], body) ← memberStart typed derived "get" body | none
  let .group 123 getter :: rest ← annotation typed body | none
  let (raw, [.group 123 setter]) ← memberStart typed derived "set" rest | none
  some ⟨initial, getter, ← parameter typed raw, setter⟩

private def slot : List Item → Bool
  | [.word self, .punct 46, .punct 35, .word n] => self == letters "this" && n == letters "n"
  | _ => false

private def baseClass (typed : Bool) (body : List Item) : Option (Int × Ident) := do
  let m ← members typed false body
  let .word ret :: tail := m.getter | none
  _root_.guard (ret == letters "return" && slot (tail.take 4))
  let [.punct 59] := tail.drop 4 | none
  _root_.guard (slot (m.setter.take 4))
  let [.punct 61, .word arg, .punct 59] := m.setter.drop 4 | none
  _root_.guard (arg == m.arg)
  some (m.initial, m.arg)

private def sign : Nat → Option Sign
  | 43 => some .add
  | 45 => some .sub
  | _ => none

private def offset (items : List Item) : Option Sign := do
  let .punct op :: tail := items | none
  _root_.guard (slot (tail.take 4))
  let [.punct 59] := tail.drop 4 | none
  sign op

private def property : Ident → List Item → Bool
  | expected, [.word obj, .punct 46, .word key] => obj == expected && key == letters "value"
  | _, _ => false

private def childClass (typed : Bool) (body : List Item) : Option (Int × Ident × Sign) := do
  let m ← members typed true body
  let .word ret :: tail := m.getter | none
  _root_.guard (ret == letters "return" && property (letters "super") (tail.take 3))
  let get ← offset (tail.drop 3)
  _root_.guard (property (letters "super") (m.setter.take 3))
  let .punct 61 :: .word arg :: tail := m.setter.drop 3 | none
  let set ← offset tail
  _root_.guard (arg == m.arg && set == get.inverse)
  some (m.initial, m.arg, get)

private def operation (child arg : Ident) (body : List Item) : Option (Ident × Option Sign) := do
  let .word kw :: .word obj :: .punct 61 :: .word ctor :: .word cls :: .group 40 [] ::
    .punct 59 :: rest := body | none
  _root_.guard (kw == letters "const" && Effect.Reader.binding obj && obj != arg && obj != child &&
    ctor == letters "new" && cls == child && arg != child)
  _root_.guard (property obj (rest.take 3))
  let .punct 61 :: rhs := rest.drop 3 | none
  let (update, tail) ← if property obj (rhs.take 3) then do
      let .punct op :: tail := rhs.drop 3 | none
      some (some (← sign op), tail)
    else some (none, rhs)
  let .word input :: .punct 59 :: .word ret :: more := tail | none
  _root_.guard (input == arg && ret == letters "return" && property obj (more.take 3))
  let [.punct 59] := more.drop 3 | none
  some (obj, update)

def read (typed : Bool) (text : List Nat) : Option File := do
  _root_.guard (clean text)
  let tokens ← lex text
  let .word a :: .word base :: .group 123 rawBase ::
    .word b :: .word child :: .word ext :: .word parent :: .group 123 rawChild ::
    .word pub :: .word fn :: .word name :: .group 40 args :: rest ← group [] [] tokens | none
  _root_.guard (a == letters "class" && b == letters "class" && ext == letters "extends" &&
    parent == base && pub == letters "export" && fn == letters "function")
  _root_.guard ([base, child, name].all Effect.Reader.binding && [base, child, name].Nodup)
  let (lower, baseParam) ← baseClass typed rawBase
  let (shift, childParam, offset) ← childClass typed rawChild
  let input ← parameter typed args
  let [.group 123 body] ← annotation typed rest | none
  let (instanceName, change) ← operation child input body
  some ⟨base, child, baseParam, childParam, lower, shift, offset, name, input, instanceName, change⟩

end Reader

def readTS := Reader.read true
def readJS := Reader.read false

def Corresponds (ts js : List Nat) (f : File) := readTS ts = some f ∧ readJS js = some f

-- One module invocation in a fresh region. The realm roots are 0 and 1.
-- Refs 2..5 are the two class objects and their public prototypes, 6..9
-- are accessor closures, and 10 is the receiver allocated by new. These
-- addresses and the two private names are local to this invocation.
def realm : ClassRealm := ⟨0,1⟩
def parent : ClassRefs := ⟨2,3⟩
def derived : ClassRefs := ⟨4,5⟩
def instanceRef : Ref := 10
def key : Key := .str [118,97,108,117,101] -- value

def label : List UInt16 := [110] -- n
def baseScope : PrivateScope := ⟨0, [label]⟩
def childScope : PrivateScope := ⟨baseScope.limit, [label]⟩
def baseBrand := baseScope.name label
def childBrand := childScope.name label

theorem distinct_brands :
    resolvePrivate [baseScope] label = some baseBrand ∧
    resolvePrivate [childScope] label = some childBrand ∧ baseBrand ≠ childBrand :=
  ⟨resolvePrivate_here [] (by simp [baseScope]), resolvePrivate_here [] (by simp [childScope]),
    PrivateScope.fresh (Nat.le_refl _) (by simp [baseScope]) _⟩

private def calculate (sign : Sign) : Val → Val → Action Val
  | .prim l, .prim r => match binary sign.op l r with
    | some (.ok v) => ret (.prim v)
    | some (.error e) => abrupt (.error e)
    | none => unsupported
  | _, _ => unsupported

private def noHooks : Hooks := fun _ _ _ => unsupported

def baseMethods : Hooks
  | 6, self, [] => privateGet noHooks self baseBrand
  | 7, self, [v] => do
    privateSet noHooks self baseBrand v
    ret .undef
  | _, _, _ => unsupported

def File.methods (f : File) : Hooks
  | 8, self, [] => do
    let superValue ← superGet baseMethods 1 derived.prototype key self
    let shift ← privateGet noHooks self childBrand
    calculate f.offset superValue shift
  | 9, self, [v] => do
    let shift ← privateGet noHooks self childBrand
    let lower ← calculate f.offset.inverse v shift
    superSet baseMethods 1 derived.prototype key lower self
    ret .undef
  | fn, self, args => baseMethods fn self args

-- Class accessors are non-enumerable, configurable, and installed on
-- the class prototype, with a shared descriptor for the method pair.
def install (s : Heap) (prototype getter setter : Ref) : Heap :=
  let desc : Descriptor := ⟨.accessor (some getter) (some setter), false, true⟩
  put s prototype ((s prototype).define key desc)

private def publish (prototype getter setter : Ref) : Action Unit :=
  fun s => some ⟨install s prototype getter setter, .ok (), []⟩

def File.construct (f : File) : Action Ref := do
  let baseCode ← defineClass f.methods realm parent .base []
    (prepared [(baseBrand, .field (.big f.lower))])
  publish parent.prototype 6 7
  let childCode ← defineClass f.methods realm derived (.subclass parent) []
    (prepared [(childBrand, .field (.big f.shift))])
  publish derived.prototype 8 9
  let ctors : Constructors := fun ref =>
    if ref == parent.ctor then some baseCode
    else if ref == derived.ctor then some childCode
    else none
  defaultConstruct f.methods ctors instanceRef derived 2 derived.ctor

def File.invoke (f : File) (v : Int) : Action Val := do
  let self ← f.construct
  let next ← match f.change with
    | none => ret (.big v)
    | some sign => do
      let old ← ordinaryGet f.methods 2 self key (.ref self)
      calculate sign old (.big v)
  requireSet (ordinarySet f.methods 2 self key next (.ref self))
  ordinaryGet f.methods 2 self key (.ref self)

def runFile (reading : Option File) (name : Ident) (input : Int) : Action Val :=
  match reading with
  | some f => if f.name = name then f.invoke input else unsupported
  | none => unsupported

def linked (s : Heap) : Heap :=
  let first := install (linkClass s realm parent .base) parent.prototype 6 7
  install (linkClass first realm derived (.subclass parent)) derived.prototype 8 9

def File.created (f : File) (s : Heap) : Heap :=
  let fresh := newInstance (linked s) instanceRef derived
  let base := attachSlots fresh instanceRef [(baseBrand, .field (.big f.lower))]
  attachSlots base instanceRef [(childBrand, .field (.big f.shift))]

def initEvents := [Event.privateAdd instanceRef baseBrand, .privateAdd instanceRef childBrand]

theorem File.initialization (f : File) (s : Heap) :
    f.construct s = some ⟨f.created s, .ok instanceRef, initEvents⟩ := by rfl'

def File.expected (f : File) (v : Int) : Int :=
  match f.change with
  | none => v
  | some op => op.apply (f.offset.apply f.lower f.shift) v

def File.stored (f : File) (v : Int) := f.offset.inverse.apply (f.expected v) f.shift

def File.after (f : File) (s : Heap) (v : Int) : Heap :=
  put (f.created s) instanceRef {
    proto := some derived.prototype
    privates := [(baseBrand, .field (.big (f.stored v))), (childBrand, .field (.big f.shift))] }

def getEvents := [Event.call 8 (.ref instanceRef) [], .call 6 (.ref instanceRef) []]

def File.events (f : File) (v : Int) : List Event :=
  initEvents ++ (if f.change.isSome then getEvents else []) ++
    [.call 9 (.ref instanceRef) [.big (f.expected v)],
     .call 7 (.ref instanceRef) [.big (f.stored v)],
     .privateSet instanceRef baseBrand (.big (f.stored v))] ++ getEvents

-- The assignment reads the old value exactly once when the update uses
-- it. Super invokes the parent accessor on the actual derived instance.
private theorem executed (f : File) (v : Int) (s : Heap) :
    f.invoke v s = some ⟨f.after s v, .ok (.big (f.offset.apply (f.stored v) f.shift)), f.events v⟩ := by
  cases f with
  | mk _ _ _ _ _ _ offset _ _ _ change =>
    cases offset <;> cases change with
    | none => rfl'
    | some op => cases op <;> rfl'

theorem File.correct (f : File) (v : Int) (s : Heap) :
    f.invoke v s = some ⟨f.after s v, .ok (.big (f.expected v)), f.events v⟩ := by
  rw [executed]
  simp only [File.stored, Sign.cancel]

theorem File.private_value (f : File) (v : Int) :
    f.stored v =
      match f.change with
      | none => f.offset.inverse.apply v f.shift
      | some op => op.apply f.lower v := by
  cases c : f.change with
  | none => simp [File.stored, File.expected, c]
  | some op =>
    cases o : f.offset <;> cases op <;>
      simp [File.stored, File.expected, c, o, Sign.apply, Sign.inverse] <;> omega

theorem File.state (f : File) (s : Heap) (v : Int) :
    let t := f.after s v
    (t derived.ctor).proto = some parent.ctor ∧
    (t derived.prototype).proto = some parent.prototype ∧
    (t parent.prototype).proto = some realm.objectPrototype ∧
    (t instanceRef).proto = some derived.prototype ∧
    (t parent.prototype).own key = some ⟨.accessor (some 6) (some 7), false, true⟩ ∧
    (t derived.prototype).own key = some ⟨.accessor (some 8) (some 9), false, true⟩ ∧
    (t instanceRef).ownKeys = [] ∧
    privateGet f.methods (.ref instanceRef) baseBrand t = ret (.big (f.stored v)) t ∧
    privateGet f.methods (.ref instanceRef) childBrand t = ret (.big f.shift) t := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl'

theorem File.frame (f : File) (s : Heap) (v : Int) {i : Ref}
    (outside : i ∉ [parent.ctor, parent.prototype, derived.ctor, derived.prototype, instanceRef]) :
    f.after s v i = s i := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
  obtain ⟨a,b,c,d,e⟩ := outside
  simp [File.after, File.created, linked, install, linkClass, newInstance, attachSlots,
    put, a, b, c, d, e]

-- A matching prototype chain cannot give the two private brands to
-- an object manufactured outside the constructors.
def File.unbranded (f : File) (s : Heap) : Heap :=
  put (f.created s) 11 { proto := some derived.prototype }

theorem File.wrong_brand (f : File) (s : Heap) (v : Int) :
    let t := f.unbranded s
    ordinaryGet f.methods 2 11 key (.ref 11) t = some ⟨t, .error (.error .typeError),
      [.call 8 (.ref 11) [], .call 6 (.ref 11) []]⟩ ∧
    ordinarySet f.methods 2 11 key (.big v) (.ref 11) t =
      some ⟨t, .error (.error .typeError), [.call 9 (.ref 11) [.big v]]⟩ := by
  constructor <;> rfl'

variable {ts js : List Nat} {f : File}

theorem Corresponds.total (matched : Corresponds ts js f) (v : Int) (s : Heap) :
    runFile (readTS ts) f.name v s = some ⟨f.after s v, .ok (.big (f.expected v)), f.events v⟩ ∧
    runFile (readJS js) f.name v s = some ⟨f.after s v, .ok (.big (f.expected v)), f.events v⟩ := by
  rw [matched.1, matched.2]
  simp [runFile, File.correct]

theorem Corresponds.private_name (matched : Corresponds ts js f) {name : Ident}
    (hidden : name ≠ f.name) (v : Int) :
    runFile (readTS ts) name v = unsupported ∧ runFile (readJS js) name v = unsupported := by
  rw [matched.1, matched.2]
  simp [runFile, Ne.symm hidden]

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ (v : Int) (s : Heap),
    runFile (readTS ts) f.name v s = some ⟨f.after s v, .ok (.big (f.expected v)), f.events v⟩ ∧
    runFile (readJS js) f.name v s = some ⟨f.after s v, .ok (.big (f.expected v)), f.events v⟩

theorem Corresponds.correct (matched : Corresponds ts js f) : ProgramCorrect ts js :=
  ⟨f, matched, matched.total⟩

def readPair (ts js : List Nat) : Option File :=
  match readTS ts, readJS js with
  | some left, some right => if left = right then some left else none
  | _, _ => none

theorem readPair_iff : readPair ts js = some f ↔ Corresponds ts js f := by
  unfold readPair Corresponds
  cases readTS ts with
  | none => simp
  | some a =>
    cases readJS js with
    | none => simp
    | some b =>
      by_cases eq : a = b
      · subst b
        simp
      · simp [eq]
        rintro rfl rfl
        exact eq rfl

theorem program_iff : (readPair ts js).isSome = true ↔ ProgramCorrect ts js := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨_, hit⟩
    exact (readPair_iff.mp hit).correct
  · rintro ⟨f, matched, _⟩
    exact ⟨f, readPair_iff.mpr matched⟩

end ECMA.Objects.Classes
