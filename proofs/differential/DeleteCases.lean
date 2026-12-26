import ObjectDeleteRead

/- Check a repeated strict delete or Reflect.deleteProperty, the newly
   visible parent value and whether a new definition can restore the key.
   The observation includes string, numeric and symbol ordering. -/
namespace DeleteCases
open ECMA.Objects ECMA.Objects.Delete

private def text (s : String) := Key.str (s.toList.map fun c => c.toNat.toUInt16)
private def inputs : List Key :=
  ["value", "0", "10", "4294967294", "4294967295", "-0", "01", "", "constructor",
    "__proto__", "toString", "hasOwnProperty"].map text ++
    [.str [0xd800], .str [0xd83d, 0xde00], .sym 0, .sym 1]
private def names := inputs ++ [text "p", .sym 4, .index 7, text "q", .sym 5, .index 2]

private def base (n : Nat) : Option Descriptor :=
  match n / 28 with
  | 0 => none
  | 1 => some ⟨.data (.big (2^130)) false, true, false⟩
  | 2 => some ⟨.data .undef true, false, false⟩
  | 3 => some ⟨.accessor none (some 3), true, false⟩
  | 4 => some ⟨.accessor (some 2) (some 3), true, false⟩
  | _ => some ⟨.accessor (some 6) none, false, false⟩

private def own (n : Nat) : Option Descriptor := do
  let kind ← match n % 7 with
    | 0 => none
    | 1 => some (Property.data (.big (-7)) false)
    | 2 => some (.data (.big 8) true)
    | 3 => some (.data .undef false)
    | 4 => some (.accessor none none)
    | 5 => some (.accessor (some 4) (some 5))
    | _ => some (.accessor (some 6) none)
  return ⟨kind, n % 2 == 0, n / 7 % 2 == 0⟩

private def heap (n : Nat) (k : Key) : Heap
  | 0 =>
    let aux : Descriptor := ⟨.data (.big 1) false, false, false⟩
    { proto := some 1, extensible := n / 14 % 2 == 0
      props := [(text "p", aux), (.sym 4, aux), (.index 7, aux)] ++
        ((own n).toList.map (k, ·)) ++ [(text "q", aux), (.sym 5, aux), (.index 2, aux)] }
  | 1 => { props := (base n).toList.map (k, ·) }
  | _ => {}

private def hooks : Hooks := fun f _ _ =>
  if f == 6 then abrupt (.thrown (.big 6)) else ret (.big (1000 + f))

private def value : Val → String
  | .prim (.big n) => toString n
  | .prim .undef => "u"
  | .prim (.bool b) => toString b
  | .ref 0 => "target"
  | _ => "?"

private def result : Except Abrupt Val → String
  | .ok v => value v
  | .error (.error .typeError) => "TypeError"
  | .error (.thrown reason) => "throw" ++ value reason
  | _ => "?"

private def event : Event → Option String
  | .call f self [] => some s!"{f}@{value self}"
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

private def render (s : Heap) (k : Key) : String :=
  let keys := (s 0).ownKeys.map fun j => toString (names.findIdx (· == j))
  String.intercalate "/" [descriptor ((s 0).own k), descriptor ((s 1).own k),
    toString (s 0).extensible, String.intercalate "," keys, toString ((s 0).proto == some 1)]

private def observe (f : File) (n : Nat) (k : Key) : Option String := do
  let s := heap n k
  let first ← f.invoke 0 k s
  let second ← f.invoke 0 k first.heap
  let get ← ordinaryGet hooks 2 0 k (.ref 0) second.heap
  let restore ← Define.Method.reflect.invoke 0 k
    { value := some (.big 99), configurable := some true } get.heap
  let calls := (first.events ++ second.events ++ get.events ++ restore.events).filterMap event
  return String.intercalate " " [render s k, result first.result, render first.heap k,
    result second.result, render second.heap k, result get.result,
    result restore.result, render restore.heap k, "[" ++ String.intercalate "," calls ++ "]"]

def run (stems : List String) : IO Unit := do
  if stems.isEmpty then throw (IO.userError "expected fixture paths")
  for stem in stems do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".mjs"))
    let some f := readPair ts js | throw (IO.userError ("unsupported delete in " ++ stem))
    let keys := if f.param.isSome then inputs else [valueKey]
    for k in keys do
      let id := names.findIdx (· == k)
      for n in [:168] do
        let some observed := observe f n k
          | throw (IO.userError s!"unsupported observation in {stem} {id} {n}")
        IO.println s!"{stem} {id} {n} {observed}"

end DeleteCases

def main := DeleteCases.run
