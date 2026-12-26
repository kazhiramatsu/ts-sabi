import ObjectScriptRead

namespace ECMA.Objects.Script.ReadTests
open Source

set_option maxRecDepth 40000
set_option maxHeartbeats 7000000

private def tsSpec := letters "export function sequence(x: bigint): bigint {
    const source = { value: x };
    const ledger = { value: 2n };
    const audit = { value: 0n };
    const box = {
        get value(): bigint {
            audit.value = 10n * audit.value + 1n;
            return ledger.value;
        },
        set value(v: bigint) {
            audit.value = 10n * audit.value + 2n;
            ledger.value = v + 1n;
        }
    };
    const alias = box;
    Object.assign(box, source, alias);
    alias.value += source.value;
    return box.value;
}

function sequence_ensures(x: bigint, result: bigint | undefined, threw: boolean, reason: bigint | undefined, ledger: bigint, audit: bigint): boolean {
    return !threw && reason === undefined && result === ledger && ledger === 2n * x + 3n && audit === 212121n;
}
"
private def jsSpec := letters "export function sequence(x) {
    const source = { value: x };
    const ledger = { value: 2n };
    const audit = { value: 0n };
    const box = {
        get value() {
            audit.value = 10n * audit.value + 1n;
            return ledger.value;
        },
        set value(v) {
            audit.value = 10n * audit.value + 2n;
            ledger.value = v + 1n;
        }
    };
    const alias = box;
    Object.assign(box, source, alias);
    alias.value += source.value;
    return box.value;
}
function sequence_ensures(x, result, threw, reason, ledger, audit) {
    return !threw && reason === undefined && result === ledger && ledger === 2n * x + 3n && audit === 212121n;
}
"

private def tsPartial := letters "export function partial(x: bigint): bigint {
    const first = { value: x + 5n };
    const balance = { value: 1n };
    const audit = { value: 0n };
    const bad = {
        get value(): bigint {
            audit.value = 10n * audit.value + 7n;
            throw balance.value - x;
        }
    };
    const sink = {
        get value(): bigint {
            return balance.value;
        },
        set value(v: bigint) {
            audit.value = 10n * audit.value + 8n;
            balance.value = 2n * v;
        }
    };
    try {
        Object.assign(sink, first, bad, first);
    } finally {
        audit.value = 10n * audit.value + 9n;
        balance.value -= 2n;
    }
    return 0n;
}

function partial_ensures(x: bigint, result: bigint | undefined, threw: boolean, reason: bigint | undefined, audit: bigint, balance: bigint): boolean {
    return threw && result === undefined && reason === x + 10n && balance === 2n * x + 8n && audit === 879n;
}
"
private def jsPartial := letters "export function partial(x) {
    const first = { value: x + 5n };
    const balance = { value: 1n };
    const audit = { value: 0n };
    const bad = {
        get value() {
            audit.value = 10n * audit.value + 7n;
            throw balance.value - x;
        }
    };
    const sink = {
        get value() {
            return balance.value;
        },
        set value(v) {
            audit.value = 10n * audit.value + 8n;
            balance.value = 2n * v;
        }
    };
    try {
        Object.assign(sink, first, bad, first);
    }
    finally {
        audit.value = 10n * audit.value + 9n;
        balance.value -= 2n;
    }
    return 0n;
}
function partial_ensures(x, result, threw, reason, audit, balance) {
    return threw && result === undefined && reason === x + 10n && balance === 2n * x + 8n && audit === 879n;
}
"

private def tsFinally := letters "export function settle(x: bigint): bigint {
    const state = { value: x };
    const audit = { value: 0n };
    const sink = {
        get value(): bigint {
            return state.value;
        },
        set value(v: bigint) {
            audit.value = 10n * audit.value + 1n;
            state.value += v;
            throw state.value;
        }
    };
    try {
        try {
            sink.value = x + 1n;
        } finally {
            audit.value = 10n * audit.value + 2n;
        }
    } catch {
        audit.value = 10n * audit.value + 3n;
        return state.value;
    } finally {
        state.value += 4n;
        audit.value = 10n * audit.value + 4n;
    }
    return 0n;
}

function settle_ensures(x: bigint, result: bigint | undefined, threw: boolean, reason: bigint | undefined, audit: bigint, state: bigint): boolean {
    return !threw && result === state - 4n && reason === undefined && state === 2n * x + 5n && audit === 1234n;
}
"
private def jsFinally := letters "export function settle(x) {
    const state = { value: x };
    const audit = { value: 0n };
    const sink = {
        get value() {
            return state.value;
        },
        set value(v) {
            audit.value = 10n * audit.value + 1n;
            state.value += v;
            throw state.value;
        }
    };
    try {
        try {
            sink.value = x + 1n;
        }
        finally {
            audit.value = 10n * audit.value + 2n;
        }
    }
    catch {
        audit.value = 10n * audit.value + 3n;
        return state.value;
    }
    finally {
        state.value += 4n;
        audit.value = 10n * audit.value + 4n;
    }
    return 0n;
}
function settle_ensures(x, result, threw, reason, audit, state) {
    return !threw && result === state - 4n && reason === undefined && state === 2n * x + 5n && audit === 1234n;
}
"

private def tsReadonly := letters "export function blocked(x: bigint): bigint | undefined {
    const state = { value: x };
    const audit = { value: 0n };
    const source = {
        get value(): bigint {
            audit.value += 1n;
            state.value -= 7n;
            return state.value;
        }
    };
    const target = {
        get value(): bigint {
            audit.value += 2n;
            return x;
        }
    };
    Object.assign(target, source);
    audit.value += 4n;
    return x;
}

function blocked_ensures(x: bigint, result: bigint | undefined, threw: boolean, reason: bigint | undefined, state: bigint, audit: bigint): boolean {
    return threw && reason === undefined && result === undefined && state === x - 7n && audit === 1n;
}
"
private def jsReadonly := letters "export function blocked(x) {
    const state = { value: x };
    const audit = { value: 0n };
    const source = {
        get value() {
            audit.value += 1n;
            state.value -= 7n;
            return state.value;
        }
    };
    const target = {
        get value() {
            audit.value += 2n;
            return x;
        }
    };
    Object.assign(target, source);
    audit.value += 4n;
    return x;
}
function blocked_ensures(x, result, threw, reason, state, audit) {
    return threw && reason === undefined && result === undefined && state === x - 7n && audit === 1n;
}
"

private def tsOverride := letters "export function replace(x: bigint): bigint {
    const a = { value: x };
    const b = { value: 2n * x };
    try {
        a.value += b.value;
        throw a.value;
    } finally {
        b.value -= x;
        return b.value;
    }
}

function replace_ensures(x: bigint, result: bigint | undefined, threw: boolean, reason: bigint | undefined, a: bigint, b: bigint): boolean {
    return !threw && result === x && reason === undefined && a + b === 4n * x;
}
"
private def jsOverride := letters "export function replace(x) {
    const a = { value: x };
    const b = { value: 2n * x };
    try {
        a.value += b.value;
        throw a.value;
    }
    finally {
        b.value -= x;
        return b.value;
    }
}
function replace_ensures(x, result, threw, reason, a, b) {
    return !threw && result === x && reason === undefined && a + b === 4n * x;
}
"

private def tsFault := letters "export function wrong(x: bigint): bigint {
    const state = { value: x };
    const box = {
        get value(): bigint {
            state.value += x;
            throw state.value;
        }
    };
    return box.value;
}

function wrong_ensures(x: bigint, result: bigint | undefined, threw: boolean, reason: bigint | undefined, state: bigint): boolean {
    return threw && reason === x && result === undefined && state === 2n * x;
}
"
private def jsFault := letters "export function wrong(x) {
    const state = { value: x };
    const box = {
        get value() {
            state.value += x;
            throw state.value;
        }
    };
    return box.value;
}
function wrong_ensures(x, result, threw, reason, state) {
    return threw && reason === x && result === undefined && state === 2n * x;
}
"

private def tsDrop := letters "export function consume(x: bigint): bigint | undefined {
    const state = { value: x };
    const source = {
        get value(): bigint {
            state.value += 1n;
            throw x;
        }
    };
    try {
        source.value;
        return x;
    } catch {
        state.value += 2n;
    }
}

function consume_ensures(x: bigint, result: bigint | undefined, threw: boolean, reason: bigint | undefined, state: bigint): boolean {
    return !threw && result === undefined && reason === undefined && state === x + 3n;
}
"
private def jsDrop := letters "export function consume(x) {
    const state = { value: x };
    const source = {
        get value() {
            state.value += 1n;
            throw x;
        }
    };
    try {
        source.value;
        return x;
    }
    catch {
        state.value += 2n;
    }
}
function consume_ensures(x, result, threw, reason, state) {
    return !threw && result === undefined && reason === undefined && state === x + 3n;
}
"

example : ProgramCorrect tsSpec jsSpec := program_iff.mp (by rfl')
example : ProgramCorrect tsPartial jsPartial := program_iff.mp (by rfl')
example : ProgramCorrect tsFinally jsFinally := program_iff.mp (by rfl')
example : ProgramCorrect tsReadonly jsReadonly := program_iff.mp (by rfl')
example : ProgramCorrect tsOverride jsOverride := program_iff.mp (by rfl')
example : ProgramCorrect tsDrop jsDrop := program_iff.mp (by rfl')

private def bad : File :=
  ⟨letters "wrong", letters "x",
    [(letters "state", .data 0), (letters "box", .accessor 0)],
    ⟨[.input],
     [⟨⟨[⟨0, .add (.read 0) .input⟩], true, .read 0⟩, none⟩],
     .seq (.exit (.read (.accessor 0))) .skip⟩,
    [(letters "state", 0)],
    [.threw true, .reason (some .input), .result none, .equal (.read 0) (.scale 2 .input)]⟩

private def violation : Observation := ⟨1, none, true, some 2, [2]⟩
private theorem wrong : Corresponds tsFault jsFault bad := readPair_iff.mp (by rfl')
example : Counterexample tsFault jsFault bad violation := wrong.exposes (by rfl')
example : ¬ProgramCorrect tsFault jsFault := wrong.refuted (o := violation) (by rfl')

example : readJS tsSpec = none := by decide +kernel
example : readTS jsSpec = none := by decide +kernel
example : readPair tsSpec jsFault = none := by decide +kernel
example : readPair tsPartial jsFinally = none := by decide +kernel

-- Perturb a small paired syntax example without changing the fixture.
private def compact (body := "target.value+=x;return target.value;")
    (getter := "return a.value;") (setter := "a.value=v;")
    (names := "a") (post := "result===a&&a===2n*x")
    (init := "const a={value:x};") (arg := "v") (output := "") :=
  letters ("export function sum(x)" ++ output ++ "{" ++ init ++
    "const target={get value(){" ++ getter ++ "},set value(" ++ arg ++ "){" ++ setter ++ "}};" ++
    body ++ "}function sum_ensures(x,result,threw,reason," ++ names ++ "){return " ++ post ++ ";}")

private def paired := letters "export function sum(x:bigint):bigint{
  const a={value:x};
  const target={get value():bigint{return a.value;},set value(v:bigint){a.value=v;}};
  target.value+=x;
  return target.value;
}
function sum_ensures(x:bigint,result:bigint|undefined,threw:boolean,reason:bigint|undefined,a:bigint):boolean{
  return result===a&&a===2n*x;
}"

example : ProgramCorrect paired (compact) := program_iff.mp (by rfl')
example : readPair paired (compact (setter := "a.value=v+1n;")) = none := by decide +kernel
example : readPair paired (compact (post := "result===a")) = none := by decide +kernel

example : ["\n", "\r", "\r\n"].all (fun br =>
    (readJS (compact (getter := "return " ++ br ++ " a.value;"))).isNone &&
    (readJS (compact (setter := "throw " ++ br ++ " v;"))).isNone &&
    (readJS (compact ("throw " ++ br ++ "x;"))).isNone) = true := by decide +kernel

example : [
    "target.value+ =x;", "target.value- =x;", "target.value++;", "target.value--;", "a.value=x*x;",
    "return target.other;", "return target.value / 1n;", "throw new Error();",
    "try{return x;}", "try{throw x;}catch(e){return e;}", "if(x){return x;}",
    "Object.assign(target,missing);", "Object.assign(target,a,,a);", "Object.assign(a,{});",
    "Reflect.set(a,value,x);", "const copy=unbound;", "const a=target;", "return a;"
  ].all (fun code => (readJS (compact code)).isNone) = true := by decide +kernel

example : [
    compact (getter := "return target.value;"), compact (getter := "return this.value;"),
    compact (getter := "return v;"), compact (getter := "return late.value;") (body := "const late=a;"),
    compact (setter := "target.value=v;"), compact (arg := "a"), compact (arg := "x"),
    compact (names := "a,a"), compact (names := "target"), compact (names := "unbound"),
    compact (post := "result==a"), compact (post := "a===x*x"), compact (post := "result===target.value"),
    compact (post := "result===a||true"), compact (output := ":bigint"), compact (output := "|undefined"),
    compact (init := "const a={value:x,other:0n};"), compact (init := "const Object={value:x};")
  ].all (fun text => (readJS text).isNone) = true := by decide +kernel

end ECMA.Objects.Script.ReadTests
