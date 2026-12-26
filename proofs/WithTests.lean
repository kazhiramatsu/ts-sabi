import WithRead

namespace ECMA.Objects.WithEnv.Tests
open Source

set_option maxRecDepth 22000
set_option maxHeartbeats 4000000

private def inheritedJS := letters r#"function inherited(x) {
    let value = x;
    const box = { __proto__: { __proto__: null, value: 2n * x + 1n } };
    with (box) {
        value = value + 3n;
        value = 2n * value;
    }
    return value + box.value;
}

function inherited_ensures(x, result) {
    return result === 5n * x + 8n;
}
"#

private def blockedJS := letters r#"function blocked(x) {
    let value = x;
    const box = { __proto__: { __proto__: null, value: x - 4n }, value: 2n * x + 1n, [Symbol.unscopables]: { __proto__: null, value: true } };
    with (box) {
        value = value + 3n;
        value = 2n * value;
    }
    return value + box.value;
}

function blocked_ensures(x, result) {
    return result === 4n * x + 7n;
}
"#

private def absentJS := letters r#"function absent(x) {
    let value = x;
    const box = { __proto__: null };
    with (box) {
        value = 1n - 2n * value;
    }
    return value;
}

function absent_ensures(x, result) {
    return result === 1n - 2n * x;
}
"#

private def wrongOuterJS := letters r#"function wrongOuter(x) {
    let value = x;
    const box = { __proto__: null, value: 2n * x + 1n, [Symbol.unscopables]: { __proto__: null, value: false } };
    with (box) {
        value = value - 2n;
    }
    return value + box.value;
}

function wrongOuter_ensures(x, result) {
    return result === 2n * x - 1n;
}
"#

example : (readScript inheritedJS).map (fun f => f.verdicts) = some [none] := by rfl'
example : (readScript blockedJS).map (fun f => f.verdicts) = some [none] := by rfl'
example : (readScript absentJS).map (fun f => f.verdicts) = some [none] := by rfl'
example : (readScript wrongOuterJS).map (fun f => f.verdicts) =
    some [some ⟨letters "wrongOuter",[1],2,1⟩] := by rfl'

example : ProgramCorrect inheritedJS := by
  have parsed : (readScript inheritedJS).isSome = true := by rfl'
  exact (readScript_iff.mp (Option.some_get parsed).symm).allProved (by rfl')

example : ¬ ProgramCorrect wrongOuterJS := by
  have parsed : (readScript wrongOuterJS).isSome = true := by rfl'
  exact (readScript_iff.mp (Option.some_get parsed).symm).refutedProgram
    (i := 0) (w := ⟨letters "wrongOuter",[1],2,1⟩) (by rfl')

example : (readScript inheritedJS).map (fun f => f.final 2) =
    some ⟨2,some 16,some 5,none⟩ := by rfl'
example : (readScript blockedJS).map (fun f => f.final 2) =
    some ⟨10,some 5,some (-2),some true⟩ := by rfl'
example : (readScript absentJS).map (fun f => f.final 2) =
    some ⟨-3,none,none,none⟩ := by rfl'
example : readScript (letters "'use strict';" ++ inheritedJS) = none := by rfl'
example : readScript (inheritedJS ++ letters "leak();") = none := by rfl'

private def exampleText (object code result : String) :=
  letters ("function f(x){let value=x;const b={" ++ object ++ "};with(b){" ++ code ++
    "}return " ++ result ++ ";}function f_ensures(x,result){return result===x;}")

example : readScript (exampleText "__proto__:null" "value=value;" "b.value") = none := by rfl'
example : readScript (exampleText "value:x" "value=value;" "value") = none := by rfl'
example : readScript (exampleText "__proto__:null" "value=missing;" "value") = none := by rfl'
example : readScript (exampleText "__proto__:null" "x=value;" "value") = none := by rfl'
example : readScript (exampleText "__proto__:null" "value=value*value;" "value") = none := by rfl'
example : readScript (exampleText "__proto__:null" "value=value;" "\nvalue") = none := by rfl'
example : readScript (exampleText "__proto__:null,[Symbol.unscopables]:{value:true}"
    "value=value;" "value") = none := by rfl'

end ECMA.Objects.WithEnv.Tests
