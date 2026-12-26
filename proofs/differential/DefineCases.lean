import ObjectDefineRead

/- The descriptor's initial state, the method completion, key order and
   end state are compared separately. A child receiver checks getter and
   setter dispatch, including abrupt completions and shadowing writes. -/
namespace DefineCases
open ECMA.Objects ECMA.Objects.Define

private def input (n : Nat) : Int := if n < 192 then -(2^130) else 17
private def setter (n : Nat) : Ref := if n < 192 then 3 else 2

private def initial (n : Nat) : Option Descriptor := do
  let v := input n
  let bits := n / 12
  let w := bits / 2 % 2 == 0
  let kind ← match n % 12 with
    | 0 => none
    | 1 => some (Property.data (.big v) w)
    | 2 => some (.data (.big (v+1)) w)
    | 3 => some (.data .undef w)
    | 4 => some (.accessor none none)
    | 5 => some (.accessor (some 2) (some (setter n)))
    | 6 => some (.accessor (some 4) (some 5))
    | 7 => some (.accessor (some 2) none)
    | 8 => some (.accessor none (some (setter n)))
    | 9 => some (.accessor (some 4) (some (setter n)))
    | 10 => some (.accessor (some 2) (some 5))
    | _ => some (.accessor (some 8) (some 9))
  return ⟨kind, bits / 4 % 2 == 0, bits / 8 % 2 == 0⟩

private def first : Key := .str [97]
private def last : Key := .str [98]
private def names := [first, key, last, Key.sym 0, Key.index 10]

private def heap (n : Nat) : Heap
  | 0 =>
    let aux : Descriptor := ⟨.data (.big 1) false, false, false⟩
    { proto := some 10, extensible := n / 12 % 2 == 0
      props := [(first, aux), (.sym 0, aux)] ++ ((initial n).toList.map (key, ·)) ++
        [(last, aux), (.index 10, aux)] }
  | 1 => { proto := some 0 }
  | 10 => { props := [(key, ⟨.accessor (some 6) (some 7), false, false⟩)] }
  | _ => {}

private def hooks : Hooks := fun f _ _ =>
  if f ≥ 8 then abrupt (.thrown (.big f)) else ret (.big (1000 + f))

private def value : Val → String
  | .prim (.big n) => toString n
  | .prim .undef => "u"
  | .prim (.bool b) => toString b
  | .ref 0 => "target"
  | .ref 1 => "child"
  | _ => "?"

private def err : Abrupt → String
  | .error .typeError => "TypeError"
  | .thrown reason => "throw" ++ value reason
  | _ => "?"

private def showResult (showValue : α → String) : Except Abrupt α → String
  | .ok v => showValue v
  | .error e => err e

private def event : Event → Option String
  | .call f self args =>
    some s!"{f}@{value self}({String.intercalate "," (args.map value)})"
  | _ => none

private def method : Option Ref → String
  | none => "u"
  | some n => toString n

private def descriptor : Option Descriptor → String
  | none => "-"
  | some d =>
    let kind := match d.kind with
      | .data v w => s!"d:{value v}:{w}"
      | .accessor g t => s!"a:{method g}:{method t}"
    s!"{kind}:{d.enumerable}:{d.configurable}"

private def render (s : Heap) : String :=
  let keys := (s 0).ownKeys.map fun k => toString (names.findIdx (· == k))
  String.intercalate "/" [descriptor ((s 0).own key), descriptor ((s 1).own key),
    toString (s 0).extensible, String.intercalate "" keys, toString ((s 0).proto == some 10)]

private def observe (f : File) (n : Nat) : Option String := do
  let s := heap n
  let v := input n
  let result ← f.invoke 0 v 2 (setter n) s
  let get ← ordinaryGet hooks 2 0 key (.ref 1) result.heap
  let set ← ordinarySet hooks 2 0 key (.big (v-1)) (.ref 1) get.heap
  let calls := (result.events ++ get.events ++ set.events).filterMap event
  return String.intercalate " " [render s, showResult value result.result,
    render result.heap, showResult value get.result, showResult toString set.result,
    render set.heap, "[" ++ String.intercalate "," calls ++ "]"]

def run (stems : List String) : IO Unit := do
  if stems.isEmpty then throw (IO.userError "expected fixture paths")
  for stem in stems do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".mjs"))
    let some f := readPair ts js | throw (IO.userError ("unsupported defineProperty in " ++ stem))
    for n in [:384] do
      let some observed := observe f n | throw (IO.userError s!"unsupported observation in {stem} {n}")
      IO.println s!"{stem} {n} {observed}"

end DefineCases

def main := DefineCases.run
