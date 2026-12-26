import ObjectVisibilityRead

namespace ECMA.Objects.Visibility.ReadTests
open Source

set_option maxRecDepth 56000
set_option maxHeartbeats 7000000

private def tsFault := letters "interface Outcome {
    stopped: boolean | undefined;
    before: boolean | undefined;
    removed: boolean | undefined;
    after: boolean | undefined;
    own: boolean;
    extensible: boolean;
    value: bigint | undefined;
}

export function inspect(x: bigint, close: boolean, strict: boolean): Outcome {
    const target: { value?: bigint } = {};
    Object.defineProperty(target, \"value\", { value: x + 1n, configurable: true });
    const proxy = new Proxy(target, {
        has(t, key) { return false; },
        deleteProperty(t, key) { Reflect.deleteProperty(t, key); return false; }
    });
    let stopped: boolean | undefined;
    let before: boolean | undefined;
    let removed: boolean | undefined;
    let after: boolean | undefined;
    if (close) {
        try {
            if (strict) { Object.preventExtensions(proxy); stopped = true; }
            else { stopped = Reflect.preventExtensions(proxy); }
        } catch { stopped = undefined; }
    }
    try { before = \"value\" in proxy; } catch { before = undefined; }
    try {
        if (strict) { removed = delete proxy.value; }
        else { removed = Reflect.deleteProperty(proxy, \"value\"); }
    } catch { removed = undefined; }
    try { after = Reflect.has(proxy, \"value\"); } catch { after = undefined; }
    return {
        stopped, before, removed, after,
        own: Object.hasOwn(target, \"value\"),
        extensible: Object.isExtensible(target),
        value: target.value
    };
}

function inspect_ensures(x: bigint, close: boolean, strict: boolean, result: Outcome): boolean {
    return result.stopped === (close ? true : undefined) &&
        result.before === (close ? undefined : false) &&
        result.removed === (strict ? undefined : false) &&
        result.after === false &&
        result.own === true &&
        result.extensible === !close &&
        result.value === x + 1n;
}
"
private def jsFault := letters "export function inspect(x, close, strict) {
    const target = {};
    Object.defineProperty(target, \"value\", { value: x + 1n, configurable: true });
    const proxy = new Proxy(target, {
        has(t, key) { return false; },
        deleteProperty(t, key) { Reflect.deleteProperty(t, key); return false; }
    });
    let stopped;
    let before;
    let removed;
    let after;
    if (close) {
        try {
            if (strict) {
                Object.preventExtensions(proxy);
                stopped = true;
            }
            else {
                stopped = Reflect.preventExtensions(proxy);
            }
        }
        catch {
            stopped = undefined;
        }
    }
    try {
        before = \"value\" in proxy;
    }
    catch {
        before = undefined;
    }
    try {
        if (strict) {
            removed = delete proxy.value;
        }
        else {
            removed = Reflect.deleteProperty(proxy, \"value\");
        }
    }
    catch {
        removed = undefined;
    }
    try {
        after = Reflect.has(proxy, \"value\");
    }
    catch {
        after = undefined;
    }
    return {
        stopped, before, removed, after,
        own: Object.hasOwn(target, \"value\"),
        extensible: Object.isExtensible(target),
        value: target.value
    };
}
function inspect_ensures(x, close, strict, result) {
    return result.stopped === (close ? true : undefined) &&
        result.before === (close ? undefined : false) &&
        result.removed === (strict ? undefined : false) &&
        result.after === false &&
        result.own === true &&
        result.extensible === !close &&
        result.value === x + 1n;
}
"

private def tsFixed := letters "interface Outcome {
    stopped: boolean | undefined;
    before: boolean | undefined;
    removed: boolean | undefined;
    after: boolean | undefined;
    own: boolean;
    extensible: boolean;
    value: bigint | undefined;
}

export function inspect(x: bigint, close: boolean, strict: boolean): Outcome {
    const target: { value?: bigint } = {};
    Object.defineProperty(target, \"value\", { value: x + 1n, configurable: false });
    const proxy = new Proxy(target, {
        preventExtensions(t) { Object.preventExtensions(t); return false; },
        has(t, key) { return false; },
        deleteProperty(t, key) { return true; }
    });
    let stopped: boolean | undefined;
    let before: boolean | undefined;
    let removed: boolean | undefined;
    let after: boolean | undefined;
    if (close) {
        try {
            if (strict) { Object.preventExtensions(proxy); stopped = true; }
            else { stopped = Reflect.preventExtensions(proxy); }
        } catch { stopped = undefined; }
    }
    try { before = \"value\" in proxy; } catch { before = undefined; }
    try {
        if (strict) { removed = delete proxy.value; }
        else { removed = Reflect.deleteProperty(proxy, \"value\"); }
    } catch { removed = undefined; }
    try { after = Reflect.has(proxy, \"value\"); } catch { after = undefined; }
    return {
        stopped, before, removed, after,
        own: Object.hasOwn(target, \"value\"),
        extensible: Object.isExtensible(target),
        value: target.value
    };
}

function inspect_ensures(x: bigint, close: boolean, strict: boolean, result: Outcome): boolean {
    return result.stopped === (close && !strict ? false : undefined) &&
        result.before === undefined &&
        result.removed === undefined &&
        result.after === undefined &&
        result.own === true &&
        result.extensible === !close &&
        result.value === x + 1n;
}
"
private def jsFixed := letters "export function inspect(x, close, strict) {
    const target = {};
    Object.defineProperty(target, \"value\", { value: x + 1n, configurable: false });
    const proxy = new Proxy(target, {
        preventExtensions(t) { Object.preventExtensions(t); return false; },
        has(t, key) { return false; },
        deleteProperty(t, key) { return true; }
    });
    let stopped;
    let before;
    let removed;
    let after;
    if (close) {
        try {
            if (strict) {
                Object.preventExtensions(proxy);
                stopped = true;
            }
            else {
                stopped = Reflect.preventExtensions(proxy);
            }
        }
        catch {
            stopped = undefined;
        }
    }
    try {
        before = \"value\" in proxy;
    }
    catch {
        before = undefined;
    }
    try {
        if (strict) {
            removed = delete proxy.value;
        }
        else {
            removed = Reflect.deleteProperty(proxy, \"value\");
        }
    }
    catch {
        removed = undefined;
    }
    try {
        after = Reflect.has(proxy, \"value\");
    }
    catch {
        after = undefined;
    }
    return {
        stopped, before, removed, after,
        own: Object.hasOwn(target, \"value\"),
        extensible: Object.isExtensible(target),
        value: target.value
    };
}
function inspect_ensures(x, close, strict, result) {
    return result.stopped === (close && !strict ? false : undefined) &&
        result.before === undefined &&
        result.removed === undefined &&
        result.after === undefined &&
        result.own === true &&
        result.extensible === !close &&
        result.value === x + 1n;
}
"

private def tsInherited := letters "interface Outcome {
    stopped: boolean | undefined;
    before: boolean | undefined;
    removed: boolean | undefined;
    after: boolean | undefined;
    own: boolean;
    extensible: boolean;
    value: bigint | undefined;
}

export function inspect(x: bigint, close: boolean, strict: boolean): Outcome {
    const target: { value?: bigint } = {};
    Object.setPrototypeOf(target, { value: x - 1n });
    Object.defineProperty(target, \"value\", { value: x + 1n, configurable: true });
    const proxy = new Proxy(target, {});
    let stopped: boolean | undefined;
    let before: boolean | undefined;
    let removed: boolean | undefined;
    let after: boolean | undefined;
    if (close) {
        try {
            if (strict) { Object.preventExtensions(proxy); stopped = true; }
            else { stopped = Reflect.preventExtensions(proxy); }
        } catch { stopped = undefined; }
    }
    try { before = \"value\" in proxy; } catch { before = undefined; }
    try {
        if (strict) { removed = delete proxy.value; }
        else { removed = Reflect.deleteProperty(proxy, \"value\"); }
    } catch { removed = undefined; }
    try { after = Reflect.has(proxy, \"value\"); } catch { after = undefined; }
    return {
        stopped, before, removed, after,
        own: Object.hasOwn(target, \"value\"),
        extensible: Object.isExtensible(target),
        value: target.value
    };
}

function inspect_ensures(x: bigint, close: boolean, strict: boolean, result: Outcome): boolean {
    return result.stopped === (close ? true : undefined) &&
        result.before === true &&
        result.removed === true &&
        result.after === true &&
        result.own === false &&
        result.extensible === !close &&
        result.value === x - 1n;
}
"
private def jsInherited := letters "export function inspect(x, close, strict) {
    const target = {};
    Object.setPrototypeOf(target, { value: x - 1n });
    Object.defineProperty(target, \"value\", { value: x + 1n, configurable: true });
    const proxy = new Proxy(target, {});
    let stopped;
    let before;
    let removed;
    let after;
    if (close) {
        try {
            if (strict) {
                Object.preventExtensions(proxy);
                stopped = true;
            }
            else {
                stopped = Reflect.preventExtensions(proxy);
            }
        }
        catch {
            stopped = undefined;
        }
    }
    try {
        before = \"value\" in proxy;
    }
    catch {
        before = undefined;
    }
    try {
        if (strict) {
            removed = delete proxy.value;
        }
        else {
            removed = Reflect.deleteProperty(proxy, \"value\");
        }
    }
    catch {
        removed = undefined;
    }
    try {
        after = Reflect.has(proxy, \"value\");
    }
    catch {
        after = undefined;
    }
    return {
        stopped, before, removed, after,
        own: Object.hasOwn(target, \"value\"),
        extensible: Object.isExtensible(target),
        value: target.value
    };
}
function inspect_ensures(x, close, strict, result) {
    return result.stopped === (close ? true : undefined) &&
        result.before === true &&
        result.removed === true &&
        result.after === true &&
        result.own === false &&
        result.extensible === !close &&
        result.value === x - 1n;
}
"

private def tsSpec := letters "interface Outcome {
    stopped: boolean | undefined;
    before: boolean | undefined;
    removed: boolean | undefined;
    after: boolean | undefined;
    own: boolean;
    extensible: boolean;
    value: bigint | undefined;
}

export function inspect(x: bigint, close: boolean, strict: boolean): Outcome {
    const target: { value?: bigint } = {};
    Object.defineProperty(target, \"value\", { value: x + 1n, configurable: true });
    const proxy = new Proxy(target, {
        has(t, key) { return false; },
        deleteProperty(t, key) { Reflect.deleteProperty(t, key); return false; }
    });
    let stopped: boolean | undefined;
    let before: boolean | undefined;
    let removed: boolean | undefined;
    let after: boolean | undefined;
    if (close) {
        try {
            if (strict) { Object.preventExtensions(proxy); stopped = true; }
            else { stopped = Reflect.preventExtensions(proxy); }
        } catch { stopped = undefined; }
    }
    try { before = \"value\" in proxy; } catch { before = undefined; }
    try {
        if (strict) { removed = delete proxy.value; }
        else { removed = Reflect.deleteProperty(proxy, \"value\"); }
    } catch { removed = undefined; }
    try { after = Reflect.has(proxy, \"value\"); } catch { after = undefined; }
    return {
        stopped, before, removed, after,
        own: Object.hasOwn(target, \"value\"),
        extensible: Object.isExtensible(target),
        value: target.value
    };
}

function inspect_ensures(x: bigint, close: boolean, strict: boolean, result: Outcome): boolean {
    return result.stopped === (close ? true : undefined) &&
        result.before === (close ? undefined : false) &&
        result.removed === (strict ? undefined : false) &&
        result.after === false &&
        result.own === false &&
        result.extensible === !close &&
        result.value === undefined;
}
"
private def jsSpec := letters "export function inspect(x, close, strict) {
    const target = {};
    Object.defineProperty(target, \"value\", { value: x + 1n, configurable: true });
    const proxy = new Proxy(target, {
        has(t, key) { return false; },
        deleteProperty(t, key) { Reflect.deleteProperty(t, key); return false; }
    });
    let stopped;
    let before;
    let removed;
    let after;
    if (close) {
        try {
            if (strict) {
                Object.preventExtensions(proxy);
                stopped = true;
            }
            else {
                stopped = Reflect.preventExtensions(proxy);
            }
        }
        catch {
            stopped = undefined;
        }
    }
    try {
        before = \"value\" in proxy;
    }
    catch {
        before = undefined;
    }
    try {
        if (strict) {
            removed = delete proxy.value;
        }
        else {
            removed = Reflect.deleteProperty(proxy, \"value\");
        }
    }
    catch {
        removed = undefined;
    }
    try {
        after = Reflect.has(proxy, \"value\");
    }
    catch {
        after = undefined;
    }
    return {
        stopped, before, removed, after,
        own: Object.hasOwn(target, \"value\"),
        extensible: Object.isExtensible(target),
        value: target.value
    };
}
function inspect_ensures(x, close, strict, result) {
    return result.stopped === (close ? true : undefined) &&
        result.before === (close ? undefined : false) &&
        result.removed === (strict ? undefined : false) &&
        result.after === false &&
        result.own === false &&
        result.extensible === !close &&
        result.value === undefined;
}
"

example : ProgramCorrect tsSpec jsSpec := program_iff.mp (by rfl')
example : ProgramCorrect tsFixed jsFixed := program_iff.mp (by rfl')
example : ProgramCorrect tsInherited jsInherited := program_iff.mp (by rfl')

private def bad : File := ⟨
  ⟨letters "inspect", letters "x", .add .input (.lit 1), none, true,
    ⟨none, some false, some ⟨true, false⟩⟩⟩,
  ⟨.branch .through (some true) none, .branch .through none (some false),
    .branch .strict none (some false), .constant (some false), .lit true, .neg .through,
    .constant (some (.add .input (.lit 1)))⟩⟩

private def violation : Observation :=
  ⟨0, false, false, none, some false, some false, some false, false, true, none⟩

private theorem wrong : Corresponds tsFault jsFault bad := readPair_iff.mp (by rfl')
example : Counterexample tsFault jsFault bad violation := wrong.exposes (by rfl')
example : ¬ProgramCorrect tsFault jsFault := wrong.refuted (o := violation) (by rfl')

example : readJS tsSpec = none := by decide +kernel
example : readTS jsSpec = none := by decide +kernel
example : readPair tsSpec jsFault = none := by decide +kernel
example : readPair tsFixed jsSpec = none := by decide +kernel

-- A has trap which closes the target before denying the key is
-- checked against the now non-extensible receiver.
private def closer : Hooks := fun _ _ _ => do
  let _ ← ordinaryPreventExtensions 2
  ret (.bool false)

example (s : Heap) (x : Int) :
    let p : Plan := ⟨x, none, true, ⟨none, some false, none⟩⟩
    let t := p.world s start
    proxy.has (Proxy.ordinary closer (· == 7) 2) 3 Classes.key t =
      some ⟨stopExtensions t 2, .error (.error .typeError),
        [.call 7 handler [target, Classes.key.value]]⟩ := by rfl'

example (s : Heap) (x : Int) :
    objectPreventExtensions ordinaryPreventExtensions (.big x) s = ret (.big x) s ∧
    reflectPreventExtensions ordinaryPreventExtensions (.big x) s = typeError s := ⟨rfl, rfl⟩

private def short (has := "return false;") (del := "Reflect.deleteProperty(t,key);return false;")
    (preventCode := "Object.preventExtensions(proxy);stopped=true;") (key := "\"value\"")
    (recover := "undefined") (before := "(close?undefined:false)")
    (own := "true") (actual := "x+1n") :=
  letters "export function inspect(x,close,strict){
    const target={};Object.defineProperty(target,'value',{value:x+1n,configurable:true});
    const proxy=new Proxy(target,{has(t,key){" ++ letters has ++
  letters "},deleteProperty(t,key){" ++ letters del ++ letters "}});
    let stopped;let before;let removed;let after;
    if(close){try{if(strict){" ++ letters preventCode ++
  letters "}else{stopped=Reflect.preventExtensions(proxy);}}catch{stopped=undefined;}}
    try{before=" ++ letters key ++ letters " in proxy;}catch{before=" ++ letters recover ++
  letters ";}try{if(strict){removed=delete proxy.value;}
    else{removed=Reflect.deleteProperty(proxy,'value');}}catch{removed=undefined;}
    try{after=Reflect.has(proxy,'value');}catch{after=undefined;}
    return {stopped,before,removed,after,own:Object.hasOwn(target,'value'),
      extensible:Object.isExtensible(target),value:target.value};}
  function inspect_ensures(x,close,strict,result){return result.stopped===(close?true:undefined)&&
    result.before===" ++ letters before ++
  letters "&&result.removed===(strict?undefined:false)&&result.after===false&&
    result.own===" ++ letters own ++ letters "&&result.extensible===!close&&result.value===" ++
  letters actual ++ letters ";}"

example : readJS (short (own := "true")) = some bad := by decide +kernel
example : [
  short (key := "'other'"), short (key := "value"), short (recover := "false"),
  short (preventCode := "Object.preventExtensions(target);stopped=true;")
  ].all (fun s => (readJS s).isNone) = true := by decide +kernel
example : [
  short (has := "return\nfalse;"), short (has := "return\rfalse;"),
  short (has := "return\r\nfalse;"), short (del := "delete t.value;return false;")
  ].all (fun s => (readJS s).isNone) = true := by decide +kernel
example : [
  short (before := "close?undefined:false"), short (own := "false||strict"),
  short (actual := "x*x"), short (has := "return key;")
  ].all (fun s => (readJS s).isNone) = true := by decide +kernel

end ECMA.Objects.Visibility.ReadTests
