import ObjectComputedRead

namespace ECMA.Objects.Computed.ReadTests
open Source

set_option maxRecDepth 48000
set_option maxHeartbeats 5000000

private def ts := letters "const left = Symbol(\"tag\");
const right = Symbol(\"tag\");

class Packet {
    [right] = 2n;
    value = 3n;
    [left] = 4n;
    [2] = 1n;
}

class Sink {
    total = 0n;
    set [left](v: bigint) { this.total = this.total * 10n + v; }
    set [right](v: bigint) { this.total = this.total * 10n + v; }
    set value(v: bigint) { this.total = this.total * 10n + v; }
    set [2](v: bigint) { this.total = this.total * 10n + v; }
}

export function collect(x: bigint): bigint {
    const source = new Packet();
    Object.defineProperty(source, \"value\", {
        enumerable: true,
        get() {
            "
private def js := letters "const left = Symbol(\"tag\");
const right = Symbol(\"tag\");
class Packet {
    [right] = 2n;
    value = 3n;
    [left] = 4n;
    [2] = 1n;
}
class Sink {
    total = 0n;
    set [left](v) { this.total = this.total * 10n + v; }
    set [right](v) { this.total = this.total * 10n + v; }
    set value(v) { this.total = this.total * 10n + v; }
    set [2](v) { this.total = this.total * 10n + v; }
}
export function collect(x) {
    const source = new Packet();
    Object.defineProperty(source, \"value\", {
        enumerable: true,
        get() {
            "
private def source := ts ++ letters "source[left] += 1n;
            return x;
        }
    });
    const target = Object.assign(new Sink(), source);
    const copy = { ...source };
    return target.total + (copy[left] ?? 0n) + copy[right];
}

function collect_ensures(
    x: bigint,
    result: bigint,
    total: bigint,
    copiedLeft: bigint | undefined,
    copiedRight: bigint,
    calls: string
): boolean {
    return result === 100n * x + 1033n && total === 100n * x + 1025n &&
        copiedLeft === 6n && copiedRight === 2n && calls === \"2,get,value,right,left,get\";
}
"
private def target := js ++ letters "source[left] += 1n;
            return x;
        }
    });
    const target = Object.assign(new Sink(), source);
    const copy = { ...source };
    return target.total + (copy[left] ?? 0n) + copy[right];
}
function collect_ensures(x, result, total, copiedLeft, copiedRight, calls) {
    return result === 100n * x + 1033n && total === 100n * x + 1025n &&
        copiedLeft === 6n && copiedRight === 2n && calls === \"2,get,value,right,left,get\";
}
"
private def sourceHidden := ts ++ letters "Object.defineProperty(source, left, { enumerable: false });
            return x;
        }
    });
    const target = Object.assign(new Sink(), source);
    const copy = { ...source };
    return target.total + (copy[left] ?? 0n) + copy[right];
}

function collect_ensures(
    x: bigint,
    result: bigint,
    total: bigint,
    copiedLeft: bigint | undefined,
    copiedRight: bigint,
    calls: string
): boolean {
    return result === 10n * x + 104n && total === 10n * x + 102n &&
        copiedLeft === undefined && copiedRight === 2n && calls === \"2,get,value,right,get\";
}
"
private def targetHidden := js ++ letters "Object.defineProperty(source, left, { enumerable: false });
            return x;
        }
    });
    const target = Object.assign(new Sink(), source);
    const copy = { ...source };
    return target.total + (copy[left] ?? 0n) + copy[right];
}
function collect_ensures(x, result, total, copiedLeft, copiedRight, calls) {
    return result === 10n * x + 104n && total === 10n * x + 102n &&
        copiedLeft === undefined && copiedRight === 2n && calls === \"2,get,value,right,get\";
}
"
private def sourceFault := ts ++ letters "source[left] += 1n;
            return x;
        }
    });
    const target = Object.assign(new Sink(), source);
    const copy = { ...source };
    return target.total + (copy[left] ?? 0n) + copy[right];
}

function collect_ensures(
    x: bigint,
    result: bigint,
    total: bigint,
    copiedLeft: bigint | undefined,
    copiedRight: bigint,
    calls: string
): boolean {
    return result === 100n * x + 1033n && total === 100n * x + 1025n &&
        copiedLeft === 5n && copiedRight === 2n && calls === \"2,get,value,right,left,get\";
}
"
private def targetFault := js ++ letters "source[left] += 1n;
            return x;
        }
    });
    const target = Object.assign(new Sink(), source);
    const copy = { ...source };
    return target.total + (copy[left] ?? 0n) + copy[right];
}
function collect_ensures(x, result, total, copiedLeft, copiedRight, calls) {
    return result === 100n * x + 1033n && total === 100n * x + 1025n &&
        copiedLeft === 5n && copiedRight === 2n && calls === \"2,get,value,right,left,get\";
}
"

private theorem visibleFound : (readPair source target).isSome = true := by rfl'
private def visible := (readPair source target).get visibleFound
private theorem visibleMatched : Corresponds source target visible :=
  readPair_iff.mp (Option.some_get visibleFound).symm
private theorem accepted : visible.verify = true := by rfl'
example : ProgramCorrect source target := visibleMatched.correct accepted

private theorem hiddenFound : (readPair sourceHidden targetHidden).isSome = true := by rfl'
private def hidden := (readPair sourceHidden targetHidden).get hiddenFound
private theorem hiddenMatched : Corresponds sourceHidden targetHidden hidden :=
  readPair_iff.mp (Option.some_get hiddenFound).symm
private theorem skipped : hidden.verify = true := by rfl'
example : ProgramCorrect sourceHidden targetHidden := hiddenMatched.correct skipped

private theorem faultFound : (readPair sourceFault targetFault).isSome = true := by rfl'
private def fault := (readPair sourceFault targetFault).get faultFound
private theorem faultMatched : Corresponds sourceFault targetFault fault :=
  readPair_iff.mp (Option.some_get faultFound).symm
private def witness : Observation := ⟨0, 1033, 1025, some 6, 2, "2,get,value,right,left,get"⟩
private theorem failed : fault.counterexample = some witness := by rfl'
example : ¬ProgramCorrect sourceFault targetFault := faultMatched.refuted failed
example : Counterexample sourceFault targetFault fault witness := faultMatched.exposes failed

private def bump : Program := ⟨false, 4, 2, 3, 1, 0, 10, true, .bump 1⟩
private def hide : Program := { bump with change := .hide }
example : visible.program = bump := by rfl'
example : hidden.program = hide := by rfl'

example : bump.keys = [indexKey, valueKey, rightKey, leftKey] := by rfl'
example : hide.keys = bump.keys := by rfl'
example : hide.copyKeys = [indexKey, valueKey, rightKey] := by rfl'
example : ({ bump with leftFirst := true } : Program).callOrder =
    "2,get,value,left,right,get" := by rfl'
example : ({ bump with enumerable := false } : Program).observe 99 =
    ⟨99, 130, 124, some 4, 2, "2,right,left"⟩ := by rfl'

-- Prove the values for every bigint directly from a heap execution.
example (s : Heap) (ok : Locals.Realm s) (x : Int) :
    ∃ out, bump.invoke x s = some out ∧
      (extract x out).map Snapshot.observed =
        some ⟨x, 100 * x + 1033, 100 * x + 1025, some 6, 2, "2,get,value,right,left,get"⟩ := by
  obtain ⟨out, ran, observed⟩ := bump.executed x s ok
  refine ⟨out, ran, ?_⟩
  rw [observed]
  have total : bump.total x = 100 * x + 1025 := by
    change ((10 + x) * 10 + 2) * 10 + 5 = _
    omega
  change some (bump.observe x) = _
  dsimp only [Program.observe]
  rw [total]
  rw [show bump.copiedLeft = some 6 by rfl', show bump.right = 2 by rfl]
  rw [show 100*x + 1025 + (some (6 : Int)).getD 0 + 2 = 100*x + 1033 by
    simp; omega]
  rfl'

example (x : Int) : hide.total x = 10 * x + 102 := by
  change (10 + x) * 10 + 2 = _
  omega

private def contract (post : String) := readJS
  (js ++ letters ("source[left] += 1n;
            return x;
        }
    });
    const target = Object.assign(new Sink(), source);
    const copy = { ...source };
    return target.total + (copy[left] ?? 0n) + copy[right];
}
function collect_ensures(x, result, total, copiedLeft, copiedRight, calls) {
return " ++ post ++ ";}"))

example : contract "copiedLeft == 6n" = none := by rfl'
example : contract "result === x * x" = none := by rfl'
example : contract "calls === x" = none := by rfl'
example : contract "\nresult === 1033n" = none := by rfl'
example : readPair source targetHidden = none := by rfl'
example : readPair source targetFault = none := by rfl'
example : readJS source = none := by rfl'
example : readTS target = none := by rfl'
example : readJS (letters "const left=Symbol.for('tag');" ++ js) = none := by rfl'

end ECMA.Objects.Computed.ReadTests
