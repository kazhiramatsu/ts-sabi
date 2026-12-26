import ObjectProxyAssign
import ObjectPrototype

/- The companion objects.mjs runs the same families of calls in Node.
   Compare the completion, observable user calls (including their arguments
   and receiver), and descriptor snapshots without invoking accessors.
   Refs 0..7 denote proxy, source, destination, prototype, handler, last
   source, array-like result and a replacement prototype. -/
namespace ObjectCases
open ECMA.Objects

private def str (s : String) : Key := .str (s.toList.map fun c => c.toNat.toUInt16)
private def a := str "a"
private def b := str "b"
private def c := str "c"
private def d := str "d"
private def data (v : Val) (writable := true) (enumerable := true) (configurable := true) :
    Descriptor := ⟨.data v writable, enumerable, configurable⟩
private def field (n : Int) := data (.big n)
private def frozen (v : Val) := data v false true false
private def access (get set : Option Ref) (en := true) (conf := true) : Descriptor :=
  ⟨.accessor get set, en, conf⟩

private def val : Val → String
  | .ref n => "r" ++ toString n
  | .prim (.sym n) => "s" ++ toString n
  | .prim (.str units) => String.ofList (units.map fun u => Char.ofNat u.toNat)
  | .prim .undef => "u"
  | .prim .null => "null"
  | .prim (.bool b) => toString b
  | .prim (.big n) => toString n ++ "n"
  | .prim (.num .nan) => "NaN"
  | .prim (.num .negZero) => "-0"
  | .prim (.num (.ord 0)) => "+0"
  | .prim (.num _) => "unexpected number"

private def keys (items : List Key) := String.intercalate "," (items.map fun k => val k.value)

private def desc (item : Descriptor) : String :=
  let kind := match item.kind with
    | .data v w => val v ++ if w then "w" else "-"
    | .accessor g s => (if g.isSome then "G" else "-") ++ if s.isSome then "S" else "-"
  kind ++ (if item.enumerable then "e" else "-") ++ if item.configurable then "c" else "-"

private def snapshot (o : Obj) :=
  let properties := o.ownKeys.map fun k => val k.value ++ ":" ++
    ((o.own k).map desc).getD "missing"
  val (o.proto.map Val.ref |>.getD (.prim .null)) ++ (if o.extensible then "+" else "-") ++
    "[" ++ String.intercalate "," properties ++ "]"

private def tag : Ref → String
  | 10 => "read"
  | 11 => "write"
  | 12 => "last"
  | 13 => "lookup"
  | 14 => "get"
  | 15 => "set"
  | 16 => "own"
  | 17 => "length"
  | n => "i" ++ toString (n - 20)

private def trace (events : List Event) := String.intercalate "," <| events.filterMap fun
  | .call fn self args => some (tag fn ++ "@" ++ val self ++ "(" ++
      String.intercalate "," (args.map val) ++ ")")
  | _ => none

private def test (label : List String) (watch : List Ref) (action : Action α) (showValue : α → String)
    (s : Heap) (observe : Heap → String := fun _ => "") : IO Unit := do
  let some out := action s | throw (IO.userError ("unsupported " ++ String.intercalate "/" label))
  let result := match out.result with
    | .ok v => showValue v
    | .error (.thrown reason) => "throw:" ++ val reason
    | .error (.error .typeError) => "TypeError"
    | .error _ => "unexpected error"
  IO.println (String.intercalate "/" label ++ " " ++ result ++ " [" ++ trace out.events ++ "] " ++
    String.intercalate " " (watch.map fun i => snapshot (out.heap i)) ++ observe out.heap)

-- Each explicit redefinition below installs a new property on an extensible
-- ordinary object, or updates an existing configurable own descriptor.
private def define (obj : Ref) (key : Key) (value : Descriptor) : Action Unit := do
  let s ← current
  commit obj ((s obj).define key value) (.define obj key (match value.kind with
    | .data v _ => v
    | _ => .undef))

private def prevent (obj : Ref) : Action Unit := fun s =>
  some ⟨put s obj { s obj with extensible := false }, .ok (), []⟩

private def readModes := ["plain", "hidden", "drop", "hide", "reveal", "reinsert", "replace",
  "mutateThrow", "reparent"]
private def writeModes := ["missing", "hidden", "writable", "readonly", "noSetter", "setter",
  "setterThrow", "lockSetter", "parentSetter", "parentReadonly", "parentWritable", "closed", "blockA"]

private def assignment (readMode writeMode sequence : String) : IO Unit := do
  let target := if sequence == "self" then 1 else 2
  let src : Obj := { props := [(a, field 1), (b, access (some 10) none (readMode != "hidden")),
    (c, data (.big 3) true (readMode != "reveal"))] }
  let base : Obj := {
    props := [(a, data (.big (-1)) (writeMode != "blockA"))],
    extensible := writeMode != "closed" }
  let parent := writeMode.startsWith "parent"
  let extra := match writeMode with
    | "hidden" => some (data (.big 6) true false false)
    | "writable" | "parentWritable" => some (field 6)
    | "readonly" | "parentReadonly" => some (frozen (.big 6))
    | "noSetter" => some (access none none)
    | "setter" | "setterThrow" | "lockSetter" | "parentSetter" => some (access none (some 11))
    | _ => none
  let s : Heap := fun
    | 1 => src
    | 2 => if parent then { base with proto := some 3 } else
        (extra.map (base.define b)).getD base
    | 3 => if parent then (extra.map (({} : Obj).define b)).getD {} else {}
    | 5 => { props := [(str "z", access (some 12) none)] }
    | 7 => { props := [(c, frozen (.big 99))] }
    | _ => {}
  let hooks : Hooks := fun
    | 10, _, [] => do
      match readMode with
      | "drop" => requireSet (ordinaryDelete 1 c)
      | "hide" => define 1 c (data (.big 3) true false)
      | "reveal" => define 1 c (field 3)
      | "reinsert" =>
        requireSet (ordinaryDelete 1 c)
        define 1 d (field 4)
        define 1 c (field 30)
      | "replace" => define 1 c (field 30)
      | "mutateThrow" =>
        define 1 d (field 4)
        abrupt (.thrown (.big (-11)))
      | "reparent" => let _ ← objectSetPrototypeOf 4 target (some 7); pure ()
      | _ => pure ()
      ret (.big 2)
    | 11, self, [arg] => do
      requireSet (writeData self (str "m") arg)
      if writeMode == "setterThrow" then abrupt (.thrown (.big (-12)))
      else
        if writeMode == "lockSetter" then prevent target
        ret .undef
    | 12, _, [] => ret (.big 5)
    | _, _, _ => unsupported
  let sources := [.undef, Val.ref 1, .prim .null] ++
    (if sequence == "repeat" then [.ref 1] else []) ++ [.ref 5]
  test ["assign", readMode, writeMode, sequence] [1,2,3]
    (objectAssign (ordinary hooks 4) target sources) val s

private def order : IO Unit := do
  let names := [Key.sym 0, str "10", str "02", str "0", str "4294967295", str "4294967294",
    .sym 1, str "2", str "1", str "-0", a, str ""]
  let source : Obj := { props := names.mapIdx (fun i k => (k, access (some (20+i)) none)) }
  let hooks : Hooks := fun fn _ _ => ret (.big (fn - 20 : Nat))
  for blocked in none :: names.map some do
    let s : Heap := fun
      | 1 => source
      | 2 => (blocked.map fun k => ({} : Obj).define k (frozen (.big 7))).getD {}
      | _ => {}
    test ["order", (blocked.map fun k => val k.value).getD "none"] [2]
      (objectAssign (ordinary hooks 1) 2 [.ref 1]) val s

private def context (hooks : Hooks) (revoked := false) : Proxy.Context :=
  ⟨0, if revoked then .revoked else .live 1 4, hooks, fun n => n ≥ 10, 8⟩

private def sameValues : List Val := [.undef, .prim .null, .bool false, .bool true, .big 0, .big 8,
  .prim (.num .nan), .prim (.num .negZero), .prim (.num (.ord 0)), .ref 8, .ref 9,
  .prim (.sym 0), .prim (.sym 1), (str "x").value]

-- A successful trap is constrained by SameValue for a frozen own data
-- property. A falsy set trap does not reach that check.
private def invariants (old proposed : Val) : IO Unit := do
  let s : Heap := fun
    | 1 => { props := [(b, frozen old)] }
    | 4 => { props := [(Proxy.getKey, data (.ref 14)), (Proxy.setKey, data (.ref 15))] }
    | _ => {}
  let name := [val old, val proposed]
  let dispatch := fun result => context fun
    | 14, _, _ => ret proposed
    | 15, _, _ => ret result
    | _, _, _ => unsupported
  let methods := (dispatch (.ref 8)).methods
  test ("get" :: name) [1] (methods.get 0 b (.ref 0)) val s
  test ("set" :: name) [1] (methods.set 0 b proposed (.ref 0)) toString s
  test ("false" :: name) [1]
    ((dispatch (.big 0)).methods.set 0 b proposed (.ref 0)) toString s

private def traps := ["forward", "null", "noncallable", "lookupThrow", "lookupChange", "success",
  "falsy", "trapThrow", "freeze", "remove", "revoked"]
private def properties := ["absent", "writable", "hidden", "frozen", "empty", "accessor",
  "getterOnly", "setterOnly", "parent", "setterThrow", "nonextensible"]

-- A proxy may be a source, a destination, or the target of a direct
-- Reflect operation. Lookup of the handler method can itself have effects.
private def proxyCase (trap property op : String) : IO Unit := do
  let raw : Obj := { props := [(a, field 1)] }
  let both := access (some 10) (some 11) true false
  let target := match property with
    | "parent" => { raw with proto := some 3 }
    | "writable" => raw.define b (field 6)
    | "hidden" => raw.define b (data (.big 6) true false)
    | "frozen" => raw.define b (frozen (.big 6))
    | "empty" => raw.define b (access none none true false)
    | "accessor" | "setterThrow" => raw.define b both
    | "getterOnly" => raw.define b (access (some 10) none true false)
    | "setterOnly" => raw.define b (access none (some 11) true false)
    | _ => raw
  let target := { target.define c (field 3) with extensible := property != "nonextensible" }
  let get := ["get", "altGet", "from"].contains op
  let handler : Obj := if trap == "forward" then {} else
    { props := [(if get then Proxy.getKey else Proxy.setKey, access (some 13) none)] }
  let s : Heap := fun
    | 1 => target
    | 2 => if op == "to" then { props := [(a, field 7), (b, field 8), (c, field 9)] } else {}
    | 3 => { props := [(b, both)] }
    | 4 => handler
    | 5 => { props := [(str "z", access (some 12) none)] }
    | _ => {}
  let effect : Action Val := do
    match trap with
    | "trapThrow" =>
      define 1 a (field 21)
      abrupt (.thrown (.big 81))
    | "freeze" =>
      if target.extensible && ((target.own b).all Descriptor.configurable) then
        define 1 b (frozen (.big 9))
    | "remove" => requireSet (ordinaryDelete 1 c)
    | _ => pure ()
    ret (if trap == "falsy" then .big 0 else .big 8)
  let hooks : Hooks := fun
    | 10, _, [] => ret (.big 6)
    | 11, _, [_] => if property == "setterThrow" then abrupt (.thrown (.big 82)) else ret .undef
    | 12, _, [] => ret (.big 5)
    | 13, _, [] => match trap with
      | "null" => ret (.prim .null)
      | "noncallable" => ret (.big 1)
      | "lookupThrow" => abrupt (.thrown (.big 80))
      | "lookupChange" => do define 1 a (field 20); ret .undef
      | _ => ret (.ref (if get then 14 else 15))
    | 14, _, [_, key, receiver] => do
      let some k := Proxy.asKey key | unsupported
      if k == b then effect else ordinaryGet (fun _ _ _ => unsupported) 2 1 k receiver
    | 15, _, [_, key, v, _] => do
      let some k := Proxy.asKey key | unsupported
      if k == b then effect else return .bool (← writeData (.ref 1) k v)
    | _, _, _ => unsupported
  let m := (context hooks (trap == "revoked")).methods
  let action : Action Val := match op with
    | "get" => m.get 0 b (.ref 0)
    | "altGet" => m.get 0 b (.ref 2)
    | "altSet" => do return .bool (← m.set 0 b (.big 8) (.ref 2))
    | "primitiveSet" => do return .bool (← m.set 0 b (.big 8) (.big 42))
    | "set" => do return .bool (← m.set 0 b (.big 8) (.ref 0))
    | "from" => objectAssign m 2 [.ref 0, .ref 5]
    | _ => objectAssign m 0 [.ref 2, .ref 5]
  test ["proxy", trap, property, op] [1,2] action val s

-- In an ownKeys list an invalid entry stops reads at once, but duplicate
-- detection comes after every element has been read. The sentinel 'undef'
-- here denotes an element getter that throws.
private def listings : List (String × List Val) :=
  let x := a.value
  let y := b.value
  let z := (Key.sym 0).value
  [("reorder", [z,y,x]), ("omitFixed", [z,x]), ("omitLoose", [y]), ("extra", [x,y,z,c.value]),
   ("duplicate", [x,y,z,x]), ("symbolDuplicate", [z,z,x,y]), ("invalid", [x,.big 3,z]),
   ("invalidThrow", [.ref 8,.undef]), ("throw", [y,.undef]),
   ("duplicateThrow", [x,x,.undef]), ("empty", [])]

private def listModes := ["normal", "close", "remove", "freeze", "fraction", "nan", "lengthBig",
  "lengthSymbol", "lengthThrow", "trapThrow", "badResult", "forward", "revoked"]

private def listing (mode : String) (closed hidden : Bool) (name : String) (items : List Val)
    (assign : Bool) : IO Unit := do
  let s : Heap := fun
    | 1 => {
      extensible := !closed
      props := [(a, field 1), (b, frozen (.big 2)), (.sym 0, data (.big 3) true (!hidden))] }
    | 4 => { props := [(Proxy.getKey, data (.ref 14))] ++ if mode == "forward" then []
        else [(Proxy.ownKeysKey, data (.ref 16))] }
    | 6 => { props := (Proxy.lengthKey, access (some 17) none) ::
        items.mapIdx fun i _ => (Key.index i, access (some (20+i)) none) }
    | _ => {}
  let hooks : Hooks := fun
    | 14, _, [_, key, receiver] => do
      let some k := Proxy.asKey key | unsupported
      ordinaryGet (fun _ _ _ => unsupported) 1 1 k receiver
    | 16, _, [_] => match mode with
      | "trapThrow" => abrupt (.thrown (.big 91))
      | "badResult" => ret (.big 4)
      | _ => ret (.ref 6)
    | 17, _, [] => match mode with
      | "lengthThrow" => abrupt (.thrown (.big 92))
      | "lengthBig" => ret (.big 2)
      | "lengthSymbol" => ret (.prim (.sym 1))
      | "fraction" => ret (.prim (.num (.ord 0x4004000000000000))) -- 2.5
      | "nan" => ret (.prim (.num .nan))
      | _ => ret (.prim (.num (.fromBig items.length)))
    | fn, _, [] => do
      if fn == 20 then
        match mode with
        | "close" => prevent 1
        | "remove" => requireSet (ordinaryDelete 1 a)
        | "freeze" => define 1 a (frozen (.big 1))
        | _ => pure ()
      let some v := items[fn - 20]? | unsupported
      if v.same .undef then abrupt (.thrown (.big 93)) else ret v
    | _, _, _ => unsupported
  let m := (context hooks (mode == "revoked")).methods
  let labels := [mode, toString closed, toString hidden, name]
  if assign then
    test ("copyKeys" :: labels) [1,2] (objectAssign m 2 [.ref 0]) val s
  else test ("ownKeys" :: labels) [1,2] (m.keys 0) keys s

private def keyCases : IO Unit := do
  for mode in listModes do
    -- A failure before inspecting any element is independent of their order.
    let variants := if ["normal", "close", "remove", "freeze", "fraction"].contains mode
      then listings else listings.take 1
    for closed in [false, true] do
      for hidden in [false, true] do
        for (name, items) in variants do
          listing mode closed hidden name items false
          listing mode closed hidden name items true

-- Use both Reflect and Object entry points. Observe a subsequent inherited
-- read, then modify the old and proposed ancestors and read again.
private def prototype (initial locked : Bool) (kind : String) (depth : Nat) (strict : Bool) :
    IO Unit := do
  let old := if initial then some 3 else none
  let tip := 4 + depth
  let s : Heap := fun
    | 1 => { proto := old, extensible := !locked }
    | 3 => { props := [(a, field 3)] }
    | i => if 4 ≤ i && i < tip then { proto := some (i+1) } else
      if i == tip then
        if kind == "cycle" then { proto := some 1 } else { props := [(a, field 4)] }
      else {}
  let proposed := match kind with
    | "clear" => none
    | "same" => old
    | "self" => some 1
    | _ => some 4
  let read := fun (heap : Heap) => match ordinaryGet (fun _ _ _ => unsupported) 12 1 a (.ref 1) heap with
    | some ⟨_, .ok v, _⟩ => val v
    | _ => "unexpected"
  let observe := fun (heap : Heap) =>
    let updated := put (put heap 3 ((heap 3).define a (field 30))) tip ((heap tip).define a (field 40))
    " " ++ read s ++ "," ++ read heap ++ "," ++ read updated
  let action : Action Val := if strict then objectSetPrototypeOf 12 1 proposed
    else do return .bool (← ordinarySetPrototypeOf 12 1 proposed)
  test ["prototype", toString initial, toString locked, kind, toString depth, toString strict]
    [1] action val s observe

private def prototypes : IO Unit := do
  for initial in [false, true] do
    for locked in [false, true] do
      for kind in ["clear", "same", "self", "chain", "cycle"] do
        let count := if ["chain", "cycle"].contains kind then 7 else 1
        for depth in [:count] do
          for strict in [false, true] do prototype initial locked kind depth strict

def run : IO Unit := do
  for readMode in readModes do
    for writeMode in writeModes do
      for sequence in ["once", "repeat"] do assignment readMode writeMode sequence
    assignment readMode "missing" "self"
  order
  for old in sameValues do
    for proposed in sameValues do invariants old proposed
  for trap in traps do
    for property in properties do
      for op in ["get", "set", "altGet", "altSet", "primitiveSet", "from", "to"] do proxyCase trap property op
  keyCases
  prototypes

end ObjectCases

def main := ObjectCases.run
