import GeneratorDelegateRules

/- Host fixtures shared with differential/DelegationCases.lean. Each
   getter and method checks its receiver and argument count. -/
namespace ECMA.GeneratorDelegate.Tests
open Objects
open Generators (Request)

inductive Mode where
  | regular | absent | nullish | noncallable | getterError | methodError
  | primitive | unfinished | doneError | valueError | finished
  deriving DecidableEq

inductive Style where
  | basic | recover | cleanup

structure Config where
  iterator : Mode := .regular
  next : Mode := .regular
  returning : Mode := .regular
  throwing : Mode := .regular

def property (m : Mode) (key : Key) (getter : Ref) : List (Key × Descriptor) :=
  if m = .absent then [] else [(key, {kind := .accessor (some getter) none})]

def heap (cfg : Config) : Objects.Heap := fun
  | 1 => {props := property cfg.iterator (.sym 0) 31}
  | 2 => {props := property cfg.next nextKey 32 ++ property cfg.returning returnKey 33 ++
      property cfg.throwing throwKey 34}
  | _ => {props := property .regular doneKey 35 ++ property .regular valueKey 36}

def changed (n : Nat) : Action Val := do
  commit 3 {proto := some 90} (.prototype 3 (some 90))
  abrupt (.thrown (.big n))

def resolveMethod (m : Mode) (getter : Ref) : Action Val :=
  match m with
  | .absent => unsupported
  | .nullish => ret (.prim .null)
  | .noncallable => ret (.ref 40)
  | .getterError => changed getter
  | _ => ret (.ref (getter + 10))

def result (m : Mode) (fn normal : Ref) : Action Val :=
  match m with
  | .methodError => changed fn
  | .primitive => ret (.big 0)
  | .unfinished => ret (.ref 11)
  | .doneError => ret (.ref 23)
  | .valueError => ret (.ref 24)
  | .finished => ret (.ref 20)
  | _ => ret (.ref normal)

def hooks (cfg : Config) : Hooks := fun fn receiver args =>
  match fn,receiver,args with
  | 31, .ref 1, [] => resolveMethod cfg.iterator 31
  | 32, .ref 2, [] => resolveMethod cfg.next 32
  | 33, .ref 2, [] => resolveMethod cfg.returning 33
  | 34, .ref 2, [] => resolveMethod cfg.throwing 34
  | 35, .ref 23, [] => changed 35
  | 35, .ref x, [] => ret (.big (if x < 20 then 0 else 1))
  | 36, .ref 24, [] => changed 36
  | 36, .ref x, [] => if x < 20 then changed 36 else ret (.big (x + 100))
  | 41, .ref 1, [] => result cfg.iterator 41 2
  | 42, .ref 2, [.prim .undef] => result cfg.next 42 10
  | 42, .ref 2, [_] => result cfg.next 42 20
  | 43, .ref 2, [] | 43, .ref 2, [_] => result cfg.returning 43 21
  | 44, .ref 2, [_] => result cfg.throwing 44 22
  | _, _, _ => unsupported

def host (cfg : Config) : Host :=
  {hooks := hooks cfg, callable := fun fn => 41 ≤ fn && fn ≤ 44}

def basic : Body :=
  .yieldStar 1 fun x => .lift (.yield x fun _ => .ret (.big 77))

def program : Style → Body
  | .basic => basic
  | .recover => basic.tryCatch fun
    | .thrown v => .finish (.returned v)
    | .error _ => .finish (.returned (.big (-5)))
  | .cleanup => basic.tryFinally (.lift (.yield (.big 88) fun _ => .done))

def run (cfg : Config) (qs : List Request) (style : Style := .basic) : Option Batch :=
  drive (host cfg) (.suspendedStart (program style)) (heap cfg) qs

def replies (cfg : Config) (qs : List Request) (style : Style := .basic) : Option (List Reply) :=
  (run cfg qs style).map Batch.replies

def first : Request := .next (.big 99)
def again : Request := .next (.big 7)
def finish : Request := .return (.big 8)
def fail : Request := .throw (.big 9)

def shared (id : Ref) : Reply := .ok (.shared id)
def yielded (n : Int) : Reply := .ok (.ordinary ⟨.big n,false⟩)
def returned (n : Int) : Reply := .ok (.ordinary ⟨.big n,true⟩)
def raised (n : Int) : Reply := .error (.thrown (.big n))
def bad : Reply := .error (.error .typeError)
def done : Reply := .ok (.ordinary ⟨.undef,true⟩)

def seen : List Objects.Event :=
  [.call 31 (.ref 1) [], .call 41 (.ref 1) [], .call 32 (.ref 2) [],
   .call 42 (.ref 2) [.undef], .call 35 (.ref 10) []]

-- The value getter on shared objects throws. It has not run when
-- suspension returns the original identity to the consumer.
example : (run {} [first]).map (fun b => (b.replies,b.events)) =
    some ([shared 10],seen) := by rfl'
example : (run {} [first,again]).map (fun b => (b.replies,b.events)) =
    some ([shared 10,yielded 120],seen ++
      [.call 42 (.ref 2) [.big 7],.call 35 (.ref 20) [],.call 36 (.ref 20) []]) := by rfl'
example : replies {} [first,again,again,again] =
    some [shared 10,yielded 120,returned 77,done] := by rfl'
example : replies {next := .finished} [first,again] =
    some [yielded 120,returned 77] := by rfl'
example : (run {} [finish,again,fail]).map (fun b => (b.replies,b.events)) =
    some ([returned 8,done,raised 9],[]) := by rfl'
example : (run {} [fail,again,finish]).map (fun b => (b.replies,b.events)) =
    some ([raised 9,done,returned 8],[]) := by rfl'

-- A completed return skips the expression continuation. An unfinished
-- return gives control back to the caller's next choice of method.
example : (run {} [first,finish]).map (fun b => (b.replies,b.events)) =
    some ([shared 10,returned 121],seen ++ [.call 33 (.ref 2) [],.call 43 (.ref 2) [.big 8],
      .call 35 (.ref 21) [],.call 36 (.ref 21) []]) := by rfl'
example : replies {returning := .absent} [first,finish,again] =
    some [shared 10,returned 8,done] := by rfl'
example : replies {returning := .nullish} [first,finish] = some [shared 10,returned 8] := by rfl'
example : replies {returning := .unfinished} [first,finish,again,again] =
    some [shared 10,shared 11,yielded 120,returned 77] := by rfl'
example : replies {returning := .unfinished} [first,finish,fail,again] =
    some [shared 10,shared 11,yielded 122,returned 77] := by rfl'
example : replies {throwing := .unfinished} [first,fail,finish] =
    some [shared 10,shared 11,returned 121] := by rfl'
example : replies {} [first,fail,again] = some [shared 10,yielded 122,returned 77] := by rfl'

-- Missing throw calls return with an empty argument list. Its result
-- must be an object, but neither done nor value is observed here.
example : (run {throwing := .absent} [first,fail]).map (fun b => (b.replies,b.events)) =
    some ([shared 10,bad],seen ++ [.call 33 (.ref 2) [],.call 43 (.ref 2) []]) := by rfl'
example : (run {throwing := .absent, returning := .doneError} [first,fail]).map
    (fun b => (b.replies,b.events)) =
    some ([shared 10,bad],seen ++ [.call 33 (.ref 2) [],.call 43 (.ref 2) []]) := by rfl'
example : (run {throwing := .nullish, returning := .methodError} [first,fail,again]).map
    (fun b => (b.replies,b.events,(b.heap 3).proto)) =
    some ([shared 10,raised 43,done],seen ++ [.call 34 (.ref 2) [],.call 33 (.ref 2) [],
      .call 43 (.ref 2) [],.prototype 3 (some 90)],some 90) := by rfl'
example : replies {throwing := .absent, returning := .getterError} [first,fail] =
    some [shared 10,raised 33] := by rfl'
example : replies {throwing := .absent, returning := .absent} [first,fail] =
    some [shared 10,bad] := by rfl'
example : (run {throwing := .noncallable, returning := .methodError} [first,fail]).map
    (fun b => (b.replies,b.events)) =
    some ([shared 10,bad],seen ++ [.call 34 (.ref 2) []]) := by rfl'
example : replies {throwing := .getterError, returning := .methodError} [first,fail] =
    some [shared 10,raised 34] := by rfl'

-- A primitive result violates the object requirement at every call site.
example : replies {iterator := .primitive} [first,again] = some [bad,done] := by rfl'
example : replies {next := .primitive} [first,again] = some [bad,done] := by rfl'
example : replies {returning := .primitive} [first,finish] = some [shared 10,bad] := by rfl'
example : replies {throwing := .primitive} [first,fail] = some [shared 10,bad] := by rfl'
example : replies {next := .noncallable} [first] = some [bad] := by rfl'
example : replies {iterator := .absent} [first] = some [bad] := by rfl'
example : replies {next := .doneError} [first] = some [raised 35] := by rfl'
example : replies {returning := .valueError} [first,finish] = some [shared 10,raised 36] := by rfl'
example : replies {throwing := .methodError} [first,fail] .recover =
    some [shared 10,returned 44] := by rfl'
example : replies {throwing := .absent} [first,fail] .recover =
    some [shared 10,returned (-5)] := by rfl'
example : replies {throwing := .absent} [first,fail,again] .cleanup =
    some [shared 10,yielded 88,bad] := by rfl'
example : replies {} [first,finish,again] .cleanup =
    some [shared 10,yielded 88,returned 121] := by rfl'
example : replies {} [first,finish,fail] .cleanup =
    some [shared 10,yielded 88,raised 9] := by rfl'

def cursor : Cursor := ⟨2,.ref 42⟩
def close (mode : Mode) (prior : Except Abrupt Val) : Option (Finish Val) :=
  let cfg : Config := {returning := mode}
  iteratorClose (host cfg) cursor prior (heap cfg)

def closingObservation (mode : Mode) (prior : Except Abrupt Val) :=
  (close mode prior).map fun out => (out.result, (out.heap 3).proto, out.events)

-- IteratorClose preserves an already thrown completion even when the
-- close getter/call mutates the heap and throws a second error.
example : closingObservation .methodError (.error (.thrown (.big 9))) =
    some (.error (.thrown (.big 9)),some 90,
      [.call 33 (.ref 2) [],.call 43 (.ref 2) [],.prototype 3 (some 90)]) := by rfl'
example : closingObservation .methodError (.ok (.big 8)) =
    some (.error (.thrown (.big 43)),some 90,
      [.call 33 (.ref 2) [],.call 43 (.ref 2) [],.prototype 3 (some 90)]) := by rfl'
example : closingObservation .getterError (.error (.thrown (.big 9))) =
    some (.error (.thrown (.big 9)),some 90,
      [.call 33 (.ref 2) [],.prototype 3 (some 90)]) := by rfl'
example : closingObservation .primitive (.ok (.big 8)) =
    some (.error (.error .typeError),none,[.call 33 (.ref 2) [],.call 43 (.ref 2) []]) := by rfl'
example : closingObservation .primitive (.error (.thrown (.big 9))) =
    some (.error (.thrown (.big 9)),none,[.call 33 (.ref 2) [],.call 43 (.ref 2) []]) := by rfl'

-- Mutation after the initial yield removes all three methods. Next is
-- still captured while return and throw must be resolved again.
def afterDelete (req : Request) : Option Reply := do
  let s ← resume (host {}) (.suspendedStart basic) first (heap {})
  let t ← resume (host {}) s.state req (put s.heap 2 {})
  some t.result

example : afterDelete again = some (yielded 120) := by rfl'
example : afterDelete finish = some (returned 8) := by rfl'
example : afterDelete fail = some bad := by rfl'

end ECMA.GeneratorDelegate.Tests
