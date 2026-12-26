import ObjectPrototypeSpecRead

namespace ECMA.Objects.Prototypes.Spec.ReadTests
open Source

set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

private def ts := letters "interface Cell {
    value?: bigint;
}

export class Marker {
    static accepts(item: Cell): boolean {
        return \"value\" in item && item instanceof Marker;
    }
}

export function adopt(item: Cell, parent: Cell | null): boolean {
    const accepted = Reflect.setPrototypeOf(item, parent);
    const repeated = Reflect.setPrototypeOf(item, parent);
    const matched = Marker.accepts(item);
    return accepted && repeated && matched;
}

function adopt_ensures(
    same: boolean,
    extensible: boolean,
    cycle: boolean,
    own: boolean,
    inherited: boolean,
    branded: boolean,
    accepted: boolean,
    repeated: boolean,
    matched: boolean,
    result: boolean
): boolean {
"
private def js := letters "export class Marker {
    static accepts(item) {
        return \"value\" in item && item instanceof Marker;
    }
}
export function adopt(item, parent) {
    const accepted = Reflect.setPrototypeOf(item, parent);
    const repeated = Reflect.setPrototypeOf(item, parent);
    const matched = Marker.accepts(item);
    return accepted && repeated && matched;
}
function adopt_ensures(same, extensible, cycle, own, inherited, branded, accepted, repeated, matched, result) {
"

private def source := ts ++ letters "    return accepted === repeated &&
        accepted === (same || (extensible && !cycle)) &&
        matched === ((own || inherited) && branded) &&
        result === (accepted && matched);
}
"
private def emitted := js ++ letters "    return accepted === repeated &&
        accepted === (same || (extensible && !cycle)) &&
        matched === ((own || inherited) && branded) &&
        result === (accepted && matched);
}
"
private theorem accepted : (readPair source emitted).isSome = true := by rfl'
private def file := (readPair source emitted).get accepted
private theorem pair : Corresponds source emitted file :=
  readPair_iff.mp (Option.some_get accepted).symm
private theorem checked : file.verify = true := by rfl'
example : ProgramCorrect source emitted := pair.correct checked
example : CorrectMethod source emitted file := pair.static_correct

private def badSource := ts ++ letters "    return accepted === (extensible && !cycle);
}
"
private def badEmitted := js ++ letters "    return accepted === (extensible && !cycle);
}
"
private theorem supported : (readPair badSource badEmitted).isSome = true := by rfl'
private def fault := (readPair badSource badEmitted).get supported
private theorem matched : Corresponds badSource badEmitted fault :=
  readPair_iff.mp (Option.some_get supported).symm
private def witness : Observation :=
  ⟨⟨.same, false, false, false, false⟩, ⟨true, true, false, false⟩⟩
private theorem failed : fault.counterexample = some witness := by rfl'
example : ¬ProgramCorrect badSource badEmitted := matched.refuted failed
example : Counterexample badSource badEmitted fault witness := matched.exposes failed

private def noHooks : Hooks := fun _ _ _ => unsupported
private def input : Heap
  | 0 => {proto := some 1}
  | 1 => {proto := some 2}
  | 2 => {props := [(key, ⟨.accessor (some 8) none, false, false⟩)]}
  | 3 => {props := [(prototypeKey, ⟨.data (.ref 2) false, false, false⟩)]}
  | 4 => {props := [(prototypeKey, ⟨.data (.big 0) false, false, false⟩)]}
  | _ => {}

-- A non-enumerable throwing getter is not read, even when inherited.
example : inOperator key 3 (.ref 0) input = some ⟨input, .ok true, []⟩ := by rfl'
example : inOperator key 2 (.ref 0) input = none := by rfl'
example : inOperator key 1 (.big 0) input = typeError input := by rfl'
example : defaultInstanceOf noHooks 1 2 3 (.ref 0) input =
    some ⟨input, .ok true, []⟩ := by rfl'
example : defaultInstanceOf noHooks 1 1 3 (.ref 2) input =
    some ⟨input, .ok false, []⟩ := by rfl'
example : defaultInstanceOf noHooks 1 1 4 (.ref 0) input = typeError input := by rfl'
example : defaultInstanceOf noHooks 1 1 4 (.big 1) input =
    some ⟨input, .ok false, []⟩ := by rfl'

private def observed (d : Profile) := do
  let out ← file.invoke noHooks Witness.site 4 0 (Witness.parent d.position) (Witness.heap d)
  let .ok value := out.result | none
  return (value, (out.heap 0).proto, out.events.length)
example : observed ⟨.cycle, true, false, true, true⟩ =
    some (⟨false, false, true, false⟩, some 1, 1) := by rfl'
example : observed ⟨.same, false, true, false, true⟩ =
    some (⟨true, true, true, true⟩, some 1, 1) := by rfl'
example : observed ⟨.separate, true, true, false, false⟩ =
    some (⟨true, true, false, false⟩, some 2, 2) := by rfl'
example : observed ⟨.separate, false, false, false, true⟩ =
    some (⟨false, false, false, false⟩, some 1, 1) := by rfl'

private def parsed (test : String) (again := "item,parent") (post := "result === matched")
    (marker := "M") (param := "x") := readJS (letters
  ("export class " ++ marker ++ "{static accepts(" ++ param ++ "){return " ++ test ++ ";}}
    export function change(item,parent){
      const accepted=Reflect.setPrototypeOf(item,parent);
      const repeated=Reflect.setPrototypeOf(" ++ again ++ ");
      const matched=" ++ marker ++ ".accepts(item);
      return matched;
    }
    function change_ensures(same,extensible,cycle,own,inherited,branded,
      accepted,repeated,matched,result){return " ++ post ++ ";}"))

example : (parsed "x instanceof M || 'value' in x").isSome = true := by rfl'
example : (parsed "x instanceof M").isSome = true := by rfl'
example : (parsed "'value' in x").isSome = true := by rfl'
example : parsed "'other' in x" = none := by rfl'
example : parsed "'value' in y" = none := by rfl'
example : parsed "x instanceof Object" = none := by rfl'
example : parsed "x instanceof M" (param := "M") = none := by rfl'
example : parsed "'value' in x" (marker := "Reflect") = none := by rfl'
example : parsed "'value' in x" "parent,item" = none := by rfl'
example : parsed "x instanceof M" (post := "result == matched") = none := by rfl'
example : parsed "x instanceof M" (post := "result === changed") = none := by rfl'
example : parsed "x instanceof M" (post := "result; return false") = none := by rfl'
example : parsed "\n'value' in x" = none := by rfl'
example : parsed "\rx instanceof M" = none := by rfl'
example : parsed "x instanceof M" (post := "\r\nresult") = none := by rfl'
example : readPair source badEmitted = none := by rfl'
example : readJS source = none := by rfl'
example : readTS emitted = none := by rfl'

end ECMA.Objects.Prototypes.Spec.ReadTests
