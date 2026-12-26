import ObjectClass

/- Run the fixed class scenarios from classes.mjs at the level of
   ClassCode and the heap. The JS engine and this runner independently
   report results, receiver identities and observable event order. -/
namespace ClassCases
open ECMA.Objects

private def realm : ClassRealm := ⟨1, 2⟩
private def parent : ClassRefs := ⟨3, 4⟩
private def child : ClassRefs := ⟨5, 6⟩
private def other : ClassRefs := ⟨7, 8⟩
private def key : Key := .str [120] -- x

-- Private method and accessor identities have no public descriptor.
-- Trace only user-visible calls and writes instrumented by the fixture.
private def trace (self : Ref) (events : List Event) : List String :=
  let atRef := fun (name : String) (x : Ref) => name ++ if x == self then "@self" else "@other"
  events.filterMap fun
    | .privateAdd x 0 => some (atRef "base" x)
    | .privateAdd x 2 => some (atRef "child" x)
    | .privateAdd x 3 => some (atRef "other" x)
    | .privateSet x 0 _ => some (atRef "writeBase" x)
    | .privateSet x 2 _ => some (atRef "writeChild" x)
    | .call fn (.ref x) _ => some (atRef (match fn with
      | 21 => "privateGet"
      | 22 => "privateSet"
      | 23 => "superGet"
      | 24 => "superSet"
      | 25 => "init"
      | _ => "unknown") x)
    | .privateAdd .. => none
    | _ => some "unexpected"

private def noHooks : Hooks := fun _ _ _ => unsupported

private def methods : Hooks
  | 21, x, [] => privateGet noHooks x 2
  | 22, x, [v] => do privateSet noHooks x 2 v; ret .undef
  | 23, x, [] => ret x
  | 24, x, [v] => do privateSet noHooks x 0 v; ret .undef
  | 25, x, [] => do privateSet noHooks x 0 (.big 8); abrupt (.thrown (.big 99))
  | _, _, _ => unsupported

private def value : Val → String
  | .prim (.big x) => toString x ++ "n"
  | _ => "unexpected value"

private def outcome (encode : α → String) : Option (Finish α) → String
  | none => "unsupported"
  | some out => match out.result with
    | .ok v => encode v
    | .error (.error .typeError) => "TypeError"
    | .error (.thrown reason) => "throw:" ++ value reason
    | _ => "unexpected error"

private def success (action : Action α) (s : Heap) : IO (Heap × α × List Event) := do
  let some out := action s | throw (IO.userError "unsupported class action")
  let .ok result := out.result | throw (IO.userError "unexpected abrupt completion")
  return (out.heap, result, out.events)

private def descriptor (s : Heap) (obj : Ref) (k : Key) (target : Ref) : List String :=
  match (s obj).own k with
  | some ⟨.data v w, e, c⟩ => [v.same (.ref target), w, e, c].map toString
  | _ => ["unexpected descriptor"]

private def has (s : Heap) (n : PrivateName) (x : Ref) :=
  outcome toString (privateIn n (.ref x) s)

private def read (s : Heap) (n : PrivateName) (x : Ref) :=
  outcome value (privateGet methods (.ref x) n s)

private def denied := fun (_ : Unit) => "unexpected write"
private def test (label : String) (answers : List String) : IO Unit :=
  IO.println (label ++ " " ++ String.intercalate "," answers)

-- Both a prototype child and a proxy have a distinct private receiver.
-- No internal proxy operation is dispatched for the private name.
private def wrapper (label : String) (s : Heap) (x : Ref) : IO Unit := do
  let set := privateSet methods (.ref x) 6 (.big 7) s
  let calls := [privateGet methods (.ref x) 0 s, privateGet methods (.ref x) 5 s]
  let events := calls.flatMap (fun out => (out.map Finish.events).getD []) ++
    (set.map Finish.events).getD []
  test label ([has s 0 x, has s 2 x] ++ calls.map (outcome value) ++
    [outcome denied set] ++ trace x events ++ [toString events.length])

def run : IO Unit := do
  let empty : Heap := fun _ => {}
  let (baseHeap, baseCode, _) ← success (defineClass methods realm parent .base
    (prepared [(1, .field (.big 11))]) (prepared [(0, .field (.big 1))])) empty
  let (otherHeap, otherCode, _) ← success (defineClass methods realm other .base []
    (prepared [(3, .field (.big 3))])) baseHeap
  let (s, childCode, _) ← success (defineClass methods realm child (.subclass parent) []
    (prepared [(4, .method 20), (5, .accessor (some 21) none), (6, .accessor none (some 22)),
      (2, .field (.big 2))])) otherHeap
  let ctors : Constructors := fun
    | 3 => some baseCode
    | 5 => some childCode
    | 7 => some otherCode
    | _ => none
  let (created, c, init) ← success (defaultConstruct methods ctors 9 child 2 child.ctor) s
  test "chains" ([(created child.ctor).proto == some parent.ctor,
    (created child.prototype).proto == some parent.prototype,
    (created c).proto == some child.prototype].map toString)
  test "links" (descriptor created child.ctor prototypeKey child.prototype ++
    descriptor created child.prototype constructorKey child.ctor)
  test "construct" (trace c init)
  test "brands" [has created 0 c, has created 2 c, toString (created c).ownKeys.length]
  let (_, v, got) ← success (privateGet methods (.ref c) 5) created
  test "fields" ([read created 0 c, value v] ++ trace c got)
  test "static" [read created 1 parent.ctor, read created 1 child.ctor]
  test "denied" [outcome denied (privateSet methods (.ref c) 4 (.big 0) created),
    outcome denied (privateSet methods (.ref c) 5 (.big 0) created), read created 6 c,
    outcome toString (privateIn 0 (.big 42) created)]
  wrapper "prototype" (put created 10 { proto := some c }) 10
  wrapper "proxy" (put created 11 { proto := (created c).proto }) 11

  let own := (created c).define key ⟨.data (.big 0) true, false, false⟩
  let withOwn := put (put created c own) parent.prototype
    ((created parent.prototype).define key ⟨.accessor (some 23) (some 24), false, true⟩)
  let get := ordinaryGet methods 3 c key (.ref c)
  let (_, receiver, reads) ← success (superGet methods 2 child.prototype key (.ref c)) withOwn
  test "superGet" ([outcome value (get withOwn), toString (receiver.same (.ref c))] ++ trace c reads)
  let (updated, _, writes) ← success (superSet methods 2 child.prototype key (.big 17) (.ref c)) withOwn
  test "superSet" ([read updated 0 c, outcome value (get updated)] ++ trace c writes)
  -- Freeze the one public property and seal the object. Private slots
  -- remain separate from the resulting non-writable descriptor.
  let frozen := put updated c { updated c with
    extensible := false
    props := [(key, ⟨.data (.big 0) false, false, false⟩)] }
  let (changed, _, written) ← success (privateSet methods (.ref c) 6 (.big 41)) frozen
  let (_, currentValue, seen) ← success (privateGet methods (.ref c) 5) changed
  test "frozen" ([read changed 0 c, value currentValue] ++ trace c (written ++ seen))
  test "cycle" [outcome toString (ordinarySetPrototypeOf 8 parent.prototype (some child.prototype) changed)]
  let (redirected, _, _) ← success (objectSetPrototypeOf 8 child.ctor (some other.ctor)) changed
  let (after, d, second) ← success (defaultConstruct methods ctors 12 child 2 child.ctor) redirected
  test "redirect" ([toString ((after d).proto == some child.prototype), has after 0 d,
    has after 2 d, has after 3 d] ++ trace d second)

  let noParent : ClassRefs := ⟨13, 14⟩
  let (no, code, _) ← success (defineClass methods realm noParent .nullParent [] []) after
  let only : Constructors := fun x => if x == noParent.ctor then some code else none
  test "null" [toString ((no noParent.ctor).proto == some realm.functionPrototype),
    toString (no noParent.prototype).proto.isNone,
    outcome toString (defaultConstruct methods only 15 noParent 2 noParent.ctor no)]
  let plan := [(4, PrivateInit.ready (.method 25)), (0, .ready (.field (.big 1))),
    (1, .compute 25), (2, .ready (.field (.big 2)))]
  let failing : ClassRefs := ⟨16, 17⟩
  let (before, failCode, _) ← success (defineClass methods realm failing .base [] plan) no
  let failTable : Constructors := fun x => if x == failing.ctor then some failCode else none
  let some out := defaultConstruct methods failTable 18 failing 1 failing.ctor before
    | throw (IO.userError "missing initializer outcome")
  test "partial" ([outcome toString (some out), has out.heap 4 18, read out.heap 0 18,
    has out.heap 1 18, has out.heap 2 18] ++ trace 18 out.events)

end ClassCases

def main : IO Unit := ClassCases.run
