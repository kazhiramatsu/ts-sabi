import ObjectProxy
import ObjectLaws
import EffectRead

/- One strict module. The global Proxy constructor is the unmodified
   intrinsic. Each call creates a private handler, two methods and a
   fresh proxy. Both traps are explicit. No proxy or handler escapes.
   The two target fields are checked at run time, independently of the
   interface annotation. Unknown shapes have no transition. -/
namespace ECMA.Objects.Proxy.SourceProgram
open Source

inductive Op where
  | add | sub | mul
  deriving DecidableEq

def Op.apply : Op → Int → Int → Int
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

-- The input is the captured numeric argument in a getter, or the value
-- actually passed by Proxy.[[Set]] in a setter.
inductive Expr where
  | literal (n : Int)
  | x | y | input
  | neg (arg : Expr)
  | binary (op : Op) (left right : Expr)
  deriving DecidableEq

inductive Verdict where
  | constant (value : Bool)
  | compare (equal : Bool) (left right : Expr)
  deriving DecidableEq

structure Getter where
  params : List Ident
  value : Expr
  deriving DecidableEq

structure Setter where
  params : List Ident
  write : Expr
  verdict : Verdict
  deriving DecidableEq

structure File where
  name : Ident
  target : Ident
  argument : Ident
  view : Ident
  getter : Getter
  setter : Setter
  getFirst : Bool
  deriving DecidableEq

namespace Reader

private def binding (name : Ident) : Bool :=
  Effect.Reader.binding name && name != letters "Proxy"

private def clean : Token → Bool
  | .word w =>
    !numberHead w || w == letters "0n" ||
      (w.head? != some 48 && w.getLast? == some 110 && w.dropLast.all decimalDigit)
  | _ => true

private def field (expected : String) : List Item → Bool
  | [.word key,.punct 58,.word ty] => key == letters expected && ty == letters "bigint"
  | _ => false

private def cell : List Item → Option (List Item)
  | .word keyword :: .word name :: .group 123 fields :: tail => do
    _root_.guard (keyword == letters "interface" && name == letters "Cell")
    let [first,last,[]] := fields.splitOnP (Item.atCode 59) | none
    _root_.guard ((field "x" first && field "y" last) || (field "y" first && field "x" last))
    some tail
  | _ => none

private def parameter (typed : Bool) (kind : String) : List Item → Option Ident
  | [.word name] => do
    _root_.guard (!typed && binding name)
    some name
  | [.word name,.punct 58,.word ty] => do
    _root_.guard (typed && ty == letters kind && binding name)
    some name
  | _ => none

private def arithmetic (obj : Ident) (input : Option Ident) : Scalar.Expr → Option Expr
  | .big n => some (.literal n)
  | .var name => if some name == input then some .input else none
  | .field (.var name) key => do
    _root_.guard (name == obj)
    if key == letters "x" then return .x
    if key == letters "y" then return .y
    none
  | .grouped e => arithmetic obj input e
  | .neg e => (arithmetic obj input e).map .neg
  | .binary op l r => do
    let kind ← match op with
      | .add => some Op.add
      | .sub => some Op.sub
      | .mul => some Op.mul
      | _ => none
    some (.binary kind (← arithmetic obj input l) (← arithmetic obj input r))
  | _ => none

private def condition (obj arg : Ident) (e : Scalar.Expr) : Option Verdict := do
  match e.ungroup with
  | .bool b => some (.constant b)
  | .binary op l r =>
    _root_.guard (op == .eq || op == .ne)
    some (.compare (op == .eq) (← arithmetic obj (some arg) l) (← arithmetic obj (some arg) r))
  | _ => none

private def getter (outer : Ident) (fuel : Nat) (items : List Item) : Option Getter := do
  let [.word keyword,.group 40 args,.group 123 (.word ret :: rest)] := items | none
  _root_.guard (keyword == letters "get" && ret == letters "return")
  let names ← (args.splitOnP (Item.atCode 44)).mapM (parameter false "")
  let obj :: _ := names | none
  _root_.guard (names.length ≤ 3 && names.Nodup)
  let (e,[.punct 59]) ← Scalar.parse fuel 1 rest | none
  let input := if names.contains outer then none else some outer
  some ⟨names,← arithmetic obj input e⟩

private def setter (typed : Bool) (fuel : Nat) (items : List Item) : Option Setter := do
  let [.word keyword,.group 40 args,.group 123 body] := items | none
  _root_.guard (keyword == letters "set")
  let target :: key :: arg :: tail := args.splitOnP (Item.atCode 44) | none
  let obj ← parameter false "" target
  let prop ← parameter false "" key
  let value ← parameter typed "bigint" arg
  let extras ← tail.mapM (parameter false "")
  let names := obj :: prop :: value :: extras
  _root_.guard (extras.length ≤ 1 && names.Nodup)
  let .word lhs :: .punct 46 :: .word y :: .punct 61 :: right := body | none
  _root_.guard (lhs == obj && y == letters "y")
  let (rhs,.punct 59 :: .word ret :: rest) ← Scalar.parse fuel 1 right | none
  _root_.guard (ret == letters "return")
  let (test,[.punct 59]) ← Scalar.parse fuel 1 rest | none
  some ⟨names,← arithmetic obj (some value) rhs,← condition obj value test⟩

private def traps (typed : Bool) (outer : Ident) (fuel : Nat) (items : List Item) :
    Option (Getter × Setter × Bool) := do
  let parts := items.splitOnP (Item.atCode 44)
  let [a,b] := if parts.getLast?.any List.isEmpty then parts.dropLast else parts | none
  if a.head?.any (Item.named "get") then
    return (← getter outer fuel a, ← setter typed fuel b, true)
  some (← getter outer fuel b, ← setter typed fuel a, false)

def read (typed : Bool) (text : List Nat) : Option File := do
  _root_.guard (text.all fun c => c < 128 && ![34,35,39,47,92,96].contains c)
  let tokens ← lex text
  _root_.guard (tokens.all clean)
  let raw ← group [] [] tokens
  let .word pub :: .word fn :: .word name :: .group 40 args :: rest ←
    if typed then cell raw else some raw | none
  _root_.guard (pub == letters "export" && fn == letters "function" && binding name)
  let [dst,arg] := args.splitOnP (Item.atCode 44) | none
  let target ← parameter typed "Cell" dst
  let input ← parameter typed "bigint" arg
  let tail ← if typed then do
      let .punct 58 :: .word ty :: more := rest | none
      _root_.guard (ty == letters "bigint")
      some more
    else some rest
  let [.group 123 body] := tail | none
  let .word decl :: .word view :: .punct 61 :: .word construct :: .word ctor ::
    .group 40 [.word dst,.punct 44,.group 123 methods] :: .punct 59 :: statements := body | none
  _root_.guard (decl == letters "const" && construct == letters "new" && ctor == letters "Proxy"
    && binding view && [target,input,view].Nodup && dst == target)
  let [.word writer,.punct 46,.word prop,.punct 61,.word rhs,.punct 59,
    .word ret,.word reader,.punct 46,.word key,.punct 59] := statements | none
  _root_.guard (writer == view && reader == view && prop == letters "x" && key == prop &&
    ret == letters "return" && rhs == input)
  let (get,set,order) ← traps typed input (text.length + 1) methods
  some ⟨name,target,input,view,get,set,order⟩

end Reader

def readTS := Reader.read true
def readJS := Reader.read false

def Corresponds (ts js : List Nat) (f : File) : Prop :=
  readTS ts = some f ∧ readJS js = some f

def xKey : Key := .str [120]
def yKey : Key := .str [121]

structure Field where
  value : Int
  writable : Bool := true
  enumerable : Bool := true
  configurable : Bool := true

def Field.descriptor (d : Field) : Descriptor :=
  ⟨.data (.big d.value) d.writable,d.enumerable,d.configurable⟩

def field? (o : Obj) (key : Key) : Option Field := do
  let some ⟨.data (.prim (.big n)) w, e, c⟩ := o.own key | none
  some ⟨n,w,e,c⟩

structure Cell where
  x : Field
  y : Field

def layout (o : Obj) : Option Cell := do
  some ⟨← field? o xKey, ← field? o yKey⟩

-- The host reserves four fresh locations starting at handler. Only the
-- target is visible to the caller. Temporary slots are restored on both
-- normal completion and throw. The events record their identities.
structure Places where
  target : Ref
  handler : Ref
  fresh : target < handler

def Places.setterRef (a : Places) := a.handler + 1
def Places.getterRef (a : Places) := a.handler + 2
def Places.receiver (a : Places) := Val.ref (a.handler + 3)
def Places.proxy (a : Places) := Proxy.live a.target a.handler

def Admitted (s : Heap) (a : Places) (c : Cell) :=
  (s a.target).own xKey = some c.x.descriptor ∧
  (s a.target).own yKey = some c.y.descriptor

private def noHooks : Hooks := fun _ _ _ => unsupported

private def readField (target : Ref) (k : Key) : Action Int := do
  let .prim (.big n) ← ordinaryGet noHooks 1 target k (.ref target) | unsupported
  ret n

def Expr.run (target : Ref) (input : Int) : Expr → Action Int
  | .literal n => ret n
  | .input => ret input
  | .x => readField target xKey
  | .y => readField target yKey
  | .neg e => do ret (-(← e.run target input))
  | .binary op l r => do
    let a ← l.run target input
    let b ← r.run target input
    ret (op.apply a b)

def Verdict.run (target : Ref) (input : Int) : Verdict → Action Bool
  | .constant b => ret b
  | .compare positive l r => do
    let a ← l.run target input
    let b ← r.run target input
    ret ((a == b) == positive)

def Getter.run (g : Getter) (target : Ref) (input : Int) : Action Val := do
  ret (.big (← g.value.run target input))

def Setter.run (setter : Setter) (target : Ref) (input : Int) : Action Val := do
  let fresh ← setter.write.run target input
  requireSet (ordinarySet noHooks 1 target yKey (.big fresh) (.ref target))
  ret (.bool (← setter.verdict.run target input))

def File.handler (f : File) (a : Places) : Obj :=
  let get : Key × Descriptor := (getKey, {kind := .data (.ref a.getterRef) true})
  let set : Key × Descriptor := (setKey, {kind := .data (.ref a.setterRef) true})
  {props := if f.getFirst then [get,set] else [set,get]}

def File.hooks (f : File) (a : Places) (captured : Int) : Hooks := fun fn _ args =>
  if fn = a.setterRef then
    match args with
    | [.ref target,_,.prim (.big input),_] => f.setter.run target input
    | _ => unsupported
  else if fn = a.getterRef then
    match args with
    | [.ref target,_,_] => f.getter.run target captured
    | _ => unsupported
  else unsupported

def File.methods (f : File) (a : Places) (input : Int) : Dispatch :=
  ordinary (f.hooks a input) (fun fn => fn == a.setterRef || fn == a.getterRef) 1

def File.action (f : File) (a : Places) (input : Int) : Action Val := do
  let d := f.methods a input
  requireSet (a.proxy.set d xKey (.big input) a.receiver)
  a.proxy.get d xKey a.receiver

def File.invoke (f : File) (a : Places) (input : Int) : Action Val := fun s => do
  let _ ← layout (s a.target)
  let out ← f.action a input (put s a.handler (f.handler a))
  some {out with heap := put out.heap a.handler (s a.handler)}

def runFile (reading : Option File) (name : Ident) (a : Places) (input : Int) : Action Val :=
  match reading with
  | some f => if f.name = name then f.invoke a input else unsupported
  | none => unsupported

-- Mathematical prediction. Only an unfrozen x permits a trap to report
-- a different value. The set and get invariants compare different values.
def Field.permits (d : Field) (v : Int) : Bool :=
  d.writable || d.configurable || v == d.value

def Cell.update (c : Cell) (n : Int) : Cell := {c with y := {c.y with value := n}}

def Expr.eval (c : Cell) (input : Int) : Expr → Int
  | .literal n => n
  | .input => input
  | .x => c.x.value
  | .y => c.y.value
  | .neg e => -(e.eval c input)
  | .binary op l r => op.apply (l.eval c input) (r.eval c input)

def Verdict.eval (c : Cell) (input : Int) : Verdict → Bool
  | .constant b => b
  | .compare positive l r => ((l.eval c input == r.eval c input) == positive)

def File.written (f : File) (c : Cell) (input : Int) : Cell :=
  c.update (f.setter.write.eval c input)

def File.allowed (f : File) (c : Cell) (input : Int) : Bool :=
  f.setter.verdict.eval (f.written c input) input && c.x.permits input

def Places.setCall (a : Places) (input : Int) : Event :=
  .call a.setterRef (.ref a.handler) [.ref a.target,xKey.value,.big input,a.receiver]

def Places.getCall (a : Places) : Event :=
  .call a.getterRef (.ref a.handler) [.ref a.target,xKey.value,a.receiver]

def write (s : Heap) (a : Places) (new : Cell) :=
  put s a.target ((s a.target).define yKey new.y.descriptor)

def failure (s : Heap) (events : List Event) : Finish Val :=
  ⟨s,.error (.error .typeError),events⟩

def File.outcome (f : File) (s : Heap) (a : Places) (c : Cell) (input : Int) : Finish Val :=
  if c.y.writable then
    let new := f.written c input
    let after := write s a new
    let events := [a.setCall input, .define a.target yKey (.big new.y.value)]
    if f.allowed c input then
      let v := f.getter.value.eval new input
      let result := if c.x.permits v then Except.ok (.big v) else .error (.error .typeError)
      ⟨after,result,events ++ [a.getCall]⟩
    else failure after events
  else failure s [a.setCall input]

variable {s : Heap} {a : Places} {c : Cell} {f : File} {ts js : List Nat} {input : Int}

theorem field_iff {obj : Obj} {key : Key} {d : Field} :
    field? obj key = some d ↔ obj.own key = some d.descriptor := by
  constructor
  · intro hit
    unfold field? at hit
    split at hit
    · cases hit
      assumption
    · contradiction
  · intro found
    simp [field?, found, Field.descriptor, Val.big]

theorem layout_iff : layout (s a.target) = some c ↔ Admitted s a c := by
  constructor
  · intro hit
    obtain ⟨_,x,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,y,hit⟩ := Option.bind_eq_some_iff.mp hit
    cases hit
    exact ⟨field_iff.mp x, field_iff.mp y⟩
  · intro admitted
    simp [layout, field_iff.mpr admitted.1, field_iff.mpr admitted.2]

theorem Admitted.temporary (ok : Admitted s a c) (handler : Obj) :
    Admitted (put s a.handler handler) a c := by
  have different := Nat.ne_of_lt a.fresh
  simpa [Admitted, different] using ok

theorem Admitted.written (ok : Admitted s a c) (file : File) (v : Int) :
    Admitted (write s a (file.written c v)) a (file.written c v) := by
  have ne : xKey ≠ yKey := by decide
  simp only [Admitted, write, put_here, Obj.own_define, Obj.own_other _ ne]
  exact ⟨ok.1,trivial⟩

private theorem read_data {d : Field} {k : Key}
    (found : (s a.target).own k = some d.descriptor) :
    readField a.target k s = some ⟨s,.ok d.value,[]⟩ := by
  have read : ordinaryGet noHooks 1 a.target k (.ref a.target) s = some ⟨s,.ok (.big d.value),[]⟩ := by
    rw [(Resolves.own found).get (extra := 0)]
    rfl
  exact bind_ok (ys := []) read rfl

theorem Expr.correct (e : Expr) (ok : Admitted s a c) (v : Int) :
    e.run a.target v s = some ⟨s,.ok (e.eval c v),[]⟩ := by
  induction e with
  | literal | input => rfl
  | x => exact read_data ok.1
  | y => exact read_data ok.2
  | neg e ih => exact bind_ok (ys := []) ih rfl
  | binary op l r left right =>
    exact bind_ok (ys := []) left (bind_ok (ys := []) right rfl)

theorem Verdict.correct (test : Verdict) (ok : Admitted s a c) (v : Int) :
    test.run a.target v s = some ⟨s,.ok (test.eval c v),[]⟩ := by
  cases test with
  | constant => rfl
  | compare positive l r =>
    exact bind_ok (ys := []) (l.correct ok v) (bind_ok (ys := []) (r.correct ok v) rfl)

theorem Getter.correct (g : Getter) (ok : Admitted s a c) (v : Int) :
    g.run a.target v s = some ⟨s,.ok (.big (g.value.eval c v)),[]⟩ :=
  bind_ok (ys := []) (g.value.correct ok v) rfl

theorem Setter.readonly (setter : Setter) (ok : Admitted s a c)
    (blocked : c.y.writable = false) (v : Int) :
    setter.run a.target v s = some (failure s []) := by
  have blockedWrite := (Resolves.own ok.2).readonly (hooks := noHooks)
    (v := .big (setter.write.eval c v)) (self := .ref a.target) (old := .big c.y.value)
    (by simp [Field.descriptor, blocked]) 0
  exact bind_ok (ys := []) (setter.write.correct ok v) (bind_error blockedWrite _)

theorem File.setter_ok (file : File) (ok : Admitted s a c)
    (writable : c.y.writable = true) (v : Int) :
    let new := file.written c v
    file.setter.run a.target v s =
      some ⟨write s a new, .ok (.bool (file.setter.verdict.eval new v)),
        [.define a.target yKey (.big new.y.value)]⟩ := by
  let new := file.written c v
  have desc : dataDescriptor (s a.target) yKey (.big new.y.value) = some new.y.descriptor := by
    simp [dataDescriptor, ok.2, Field.descriptor, writable, new, File.written, Cell.update]
  have updated := (Resolves.own ok.2).writable (hooks := noHooks) (old := .big c.y.value)
    (by simp [Field.descriptor, writable]) desc 0
  have strict : requireSet (ordinarySet noHooks 1 a.target yKey (.big new.y.value) (.ref a.target)) s =
      some ⟨write s a new,.ok (),[.define a.target yKey (.big new.y.value)]⟩ :=
    bind_ok (ys := []) updated rfl
  have verdict := file.setter.verdict.correct (ok.written file v) v
  exact bind_ok (ys := [_]) (file.setter.write.correct ok v)
    (bind_ok (ys := []) strict (bind_ok (ys := []) verdict rfl))

private theorem setter_lookup (present : s a.handler = f.handler a) (v : Int) :
    method (f.methods a v) a.handler setKey s = some ⟨s,.ok (some a.setterRef),[]⟩ := by
  have found : (s a.handler).own setKey = some {kind := .data (.ref a.setterRef) true} := by
    rw [present, File.handler]
    split <;> rfl'
  apply method_callable
  · change ordinaryGet _ 1 _ _ _ _ = _
    rw [(Resolves.own found).get (extra := 0)]
    rfl
  · simp [File.methods, ordinary]

private theorem getter_lookup (present : s a.handler = f.handler a) (v : Int) :
    method (f.methods a v) a.handler getKey s = some ⟨s,.ok (some a.getterRef),[]⟩ := by
  have found : (s a.handler).own getKey = some {kind := .data (.ref a.getterRef) true} := by
    rw [present, File.handler]
    split <;> rfl'
  apply method_callable
  · change ordinaryGet _ 1 _ _ _ _ = _
    rw [(Resolves.own found).get (extra := 0)]
    rfl
  · simp [File.methods, ordinary]

private theorem set_body (f : File) (a : Places) (v : Int) :
    (f.methods a v).hooks a.setterRef (.ref a.handler)
      [.ref a.target, xKey.value, .big v, a.receiver] = f.setter.run a.target v := by
  simp [File.methods, ordinary, File.hooks, Val.big]

private theorem get_body (f : File) (a : Places) (v : Int) :
    (f.methods a v).hooks a.getterRef (.ref a.handler)
      [.ref a.target, xKey.value, a.receiver] = f.getter.run a.target v := by
  have ne : a.getterRef ≠ a.setterRef := Nat.succ_ne_self _
  simp [File.methods, ordinary, File.hooks, ne]

private theorem same_big (x y : Int) : (Val.big x).same (.big y) = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  simp [Val.same_iff, Val.big]

theorem Field.get (d : Field) (v : Int) :
    getResult (some d.descriptor) (.big v) =
      if d.permits v then .ok (.big v) else .error (.error .typeError) := by
  obtain ⟨old,w,e,c⟩ := d
  cases w <;> cases c <;> simp [getResult, Field.descriptor, Field.permits, same_big]

theorem Field.set (d : Field) (v : Int) (agreed : Bool) :
    setResult (some d.descriptor) (.big v) (.bool agreed) =
      if agreed then (if d.permits v then .ok true else .error (.error .typeError))
      else .ok false := by
  obtain ⟨old,w,e,c⟩ := d
  cases w <;> cases c <;> cases agreed <;>
    simp [setResult, Field.descriptor, Field.permits, same_big, Val.truth, Val.bool, truthy]

private theorem strict_result {first : Action Bool} {t : Heap} {d : Field}
    {agreed : Bool} {events : List Event}
    (ran : first s = some ⟨t,setResult (some d.descriptor) (.big input) (.bool agreed),events⟩) :
    requireSet first s = some ⟨t, if agreed && d.permits input then .ok () else
      .error (.error .typeError), events⟩ := by
  rw [Field.set] at ran
  cases agreed <;> cases permitted : d.permits input <;>
    simp [requireSet, Bind.bind, bindAction, ran, permitted, typeError, abrupt, ret]

theorem trapped_read (ok : Admitted s a c) (present : s a.handler = f.handler a) (v : Int) :
    let value := f.getter.value.eval c v
    a.proxy.get (f.methods a v) xKey a.receiver s =
      some ⟨s, if c.x.permits value then .ok (.big value) else .error (.error .typeError),
        [a.getCall]⟩ := by
  have body := congrArg (fun op : Action Val => op s) (get_body f a v)
  have hit := trapped_get (k := xKey) (receiver := a.receiver) (getter_lookup present v)
    (body.trans (f.getter.correct ok v))
  rw [ok.1, Field.get] at hit
  exact hit

theorem blocked_write (ok : Admitted s a c) (present : s a.handler = f.handler a)
    (blocked : c.y.writable = false) (v : Int) :
    requireSet (a.proxy.set (f.methods a v) xKey (.big v) a.receiver) s =
      some ⟨s,.error (.error .typeError),[a.setCall v]⟩ := by
  have body := congrArg (fun op : Action Val => op s) (set_body f a v)
  have call := body.trans (f.setter.readonly ok blocked v)
  have hit : a.proxy.set (f.methods a v) xKey (.big v) a.receiver s =
      some ⟨s,.error (.error .typeError),[a.setCall v]⟩ :=
    trap_error (args := [xKey.value,.big v,a.receiver]) (ys := [])
      (setter_lookup present v) call
  exact bind_error hit _

theorem trapped_write (ok : Admitted s a c) (present : s a.handler = f.handler a)
    (writable : c.y.writable = true) (v : Int) :
    let new := f.written c v
    requireSet (a.proxy.set (f.methods a v) xKey (.big v) a.receiver) s =
      some ⟨write s a new, if f.allowed c v then .ok () else .error (.error .typeError),
        [a.setCall v,.define a.target yKey (.big new.y.value)]⟩ := by
  have body := congrArg (fun op : Action Val => op s) (set_body f a v)
  have hit := trapped_set (k := xKey) (receiver := a.receiver) (setter_lookup present v)
    (body.trans (f.setter_ok ok writable v))
  rw [(ok.written f v).1] at hit
  exact strict_result hit

theorem File.action_correct (ok : Admitted s a c) (present : s a.handler = f.handler a)
    (v : Int) : f.action a v s = some (f.outcome s a c v) := by
  cases writable : c.y.writable with
  | false =>
    simp only [File.outcome, writable, Bool.false_eq_true, ↓reduceIte]
    exact bind_error (blocked_write ok present writable v) _
  | true =>
    have set := trapped_write ok present writable v
    have still : (write s a (f.written c v)) a.handler = f.handler a :=
      (put_other _ _ (Nat.ne_of_gt a.fresh)).trans present
    cases valid : f.allowed c v with
    | false =>
      simp only [File.outcome, writable, valid, Bool.false_eq_true, ↓reduceIte] at set ⊢
      exact bind_error set _
    | true =>
      simp only [File.outcome, writable, valid, ↓reduceIte] at set ⊢
      exact bind_ok set (trapped_read (ok.written f v) still v)

private theorem restore (s : Heap) (loc : Ref) (obj : Obj) :
    put (put s loc obj) loc (s loc) = s := by
  funext i
  by_cases same : i = loc <;> simp [put,same]

private theorem restore_write (s : Heap) (a : Places) (obj : Obj) (after : Cell) :
    put (write (put s a.handler obj) a after) a.handler (s a.handler) = write s a after := by
  funext i
  have apart := Nat.ne_of_lt a.fresh
  by_cases handler : i = a.handler
  · simp [handler,write,Ne.symm apart]
  by_cases target : i = a.target <;> simp [write, handler, target, apart]

theorem File.correct (file : File) (ok : Admitted s a c) (v : Int) :
    file.invoke a v s = some (file.outcome s a c v) := by
  have exec := File.action_correct (ok.temporary (file.handler a)) (put_here _ _ _) v
  rw [File.invoke, layout_iff.mpr ok]
  simp only [Option.bind_eq_bind, Option.bind_some, exec]
  cases writable : c.y.writable <;> cases valid : file.allowed c v <;>
    simp [File.outcome, writable, valid, failure, restore, restore_write]

theorem File.unsupported_layout (file : File) (bad : layout (s a.target) = none) (v : Int) :
    file.invoke a v s = none := by simp [File.invoke, bad]

theorem File.frame {other : Ref} (ne : other ≠ a.target) :
    (f.outcome s a c input).heap other = s other := by
  cases writable : c.y.writable <;> cases valid : f.allowed c input <;>
    simp [File.outcome, writable, valid, failure, write, ne]

theorem File.values (file : File) (ok : Admitted s a c) (v : Int) :
    Admitted (file.outcome s a c v).heap a
      (if c.y.writable then file.written c v else c) := by
  cases writable : c.y.writable <;> cases valid : file.allowed c v <;>
    simp only [File.outcome,writable,valid,Bool.false_eq_true,↓reduceIte,failure] <;>
    first | exact ok | exact ok.written _ _

theorem File.result (file : File) (s : Heap) (a : Places) (cell : Cell) (v : Int) :
    let read := file.getter.value.eval (file.written cell v) v
    (file.outcome s a cell v).result =
      if cell.y.writable && file.allowed cell v && cell.x.permits read then .ok (.big read)
      else .error (.error .typeError) := by
  cases writable : cell.y.writable <;> cases valid : file.allowed cell v <;>
    simp [File.outcome,writable,valid,failure]

theorem Corresponds.run_eq (matched : Corresponds ts js f) (name : Ident) (a : Places) (v : Int) :
    runFile (readTS ts) name a v = runFile (readJS js) name a v := by
  rw [matched.1, matched.2]

theorem Corresponds.call (matched : Corresponds ts js f) (a : Places) (v : Int) :
    runFile (readTS ts) f.name a v = f.invoke a v ∧
    runFile (readJS js) f.name a v = f.invoke a v := by
  rw [matched.1, matched.2]
  simp [runFile]

theorem Corresponds.private_name (matched : Corresponds ts js f) {name : Ident}
    (hidden : name ≠ f.name) (a : Places) (v : Int) :
    runFile (readTS ts) name a v = unsupported ∧
    runFile (readJS js) name a v = unsupported := by
  rw [matched.1, matched.2]
  simp [runFile, Ne.symm hidden]

theorem Corresponds.total (matched : Corresponds ts js f) (v : Int) (ok : Admitted s a c) :
    runFile (readTS ts) f.name a v s = some (f.outcome s a c v) ∧
    runFile (readJS js) f.name a v s = some (f.outcome s a c v) := by
  rw [(matched.call _ _).1,(matched.call _ _).2]
  exact ⟨f.correct ok v,f.correct ok v⟩

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧
    ∀ (s : Heap) (a : Places) (c : Cell) (v : Int), Admitted s a c →
      runFile (readTS ts) f.name a v s = some (f.outcome s a c v) ∧
      runFile (readJS js) f.name a v s = some (f.outcome s a c v)

theorem Corresponds.correct (matched : Corresponds ts js f) : ProgramCorrect ts js :=
  ⟨f, matched, fun _ _ _ v ok => matched.total v ok⟩

def readPair (ts js : List Nat) : Option File := do
  let source ← readTS ts
  let target ← readJS js
  if source = target then some source else none

theorem readPair_iff : readPair ts js = some f ↔ Corresponds ts js f := by
  constructor
  · intro accepted
    obtain ⟨left, source, rest⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨right, target, rest⟩ := Option.bind_eq_some_iff.mp rest
    split at rest
    · subst right
      cases rest
      exact ⟨source,target⟩
    · contradiction
  · intro pair
    simp [readPair, pair.1, pair.2]

theorem program_iff : (readPair ts js).isSome = true ↔ ProgramCorrect ts js := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨_, hit⟩
    exact (readPair_iff.mp hit).correct
  · rintro ⟨f, pair, _⟩
    exact ⟨f, readPair_iff.mpr pair⟩

end ECMA.Objects.Proxy.SourceProgram
