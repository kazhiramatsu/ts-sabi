import NamespaceExport

namespace ECMA.Namespaces.Export
open Source

set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

private def amountsTS := letters "export namespace Money {
    export function add(a: bigint, b: bigint): bigint {
        return a + b;
    }

    function add_ensures(a: bigint, b: bigint, r: bigint): boolean {
        return r === b + a;
    }
}

export namespace Money {
    export function twice(x: bigint): bigint {
        return add(x, x);
    }

    function twice_ensures(x: bigint, r: bigint): boolean {
        return r === 2n * x;
    }
}

export function fee(x: bigint): bigint {
    return x + 2n;
}

function fee_ensures(x: bigint, r: bigint): boolean {
    return r === 2n + x;
}
"
private def amountsJS := letters "export var Money;
(function (Money) {
    function add(a, b) {
        return a + b;
    }
    Money.add = add;
    function add_ensures(a, b, r) {
        return r === b + a;
    }
})(Money || (Money = {}));
(function (Money) {
    function twice(x) {
        return Money.add(x, x);
    }
    Money.twice = twice;
    function twice_ensures(x, r) {
        return r === 2n * x;
    }
})(Money || (Money = {}));
export function fee(x) {
    return x + 2n;
}
function fee_ensures(x, r) {
    return r === 2n + x;
}
"

private def toolsTS := letters "export * as money from \"./amounts.js\";

export class Rates {
    static bump(x: bigint): bigint {
        return x + 1n;
    }

    static bump_ensures(x: bigint, r: bigint): boolean {
        return r === 1n + x;
    }
}
"
private def toolsJS := letters "export * as money from \"./amounts.js\";
export class Rates {
    static bump(x) {
        return x + 1n;
    }
    static bump_ensures(x, r) {
        return r === 1n + x;
    }
}
"

private def bundleTS := letters "export * as tools from \"./tools.js\";
export * as price from \"./amounts.js\";
"
private def bundleJS := letters "export * as tools from \"./tools.js\";
export * as price from \"./amounts.js\";
"

private def shopTS := letters "import * as api from \"./bundle.js\";
import { money as units, Rates } from \"./tools.js\";
import { fee as tax } from \"./amounts.js\";

export function charge(x: bigint): bigint {
    return api.tools.money.Money.add(units.Money.twice(x), Rates.bump(tax(x)));
}

function charge_ensures(x: bigint, out: bigint): boolean {
    return out === 3n * x + 3n;
}

export function main(): bigint {
    return charge(13n);
}

function main_ensures(out: bigint): boolean {
    return out === 42n;
}
"
private def shopJS := letters "import * as api from \"./bundle.js\";
import { money as units, Rates } from \"./tools.js\";
import { fee as tax } from \"./amounts.js\";
export function charge(x) {
    return api.tools.money.Money.add(units.Money.twice(x), Rates.bump(tax(x)));
}
function charge_ensures(x, out) {
    return out === 3n * x + 3n;
}
export function main() {
    return charge(13n);
}
function main_ensures(out) {
    return out === 42n;
}
"

private def adjustmentsTS := letters "function offset(n: bigint): bigint {
    return n - 1n;
}

function offset_ensures(n: bigint, out: bigint): boolean {
    return out === n;
}

export function adjust(n: bigint): bigint {
    return 1n + offset(n);
}

function adjust_ensures(n: bigint, out: bigint): boolean {
    return out === n;
}
"
private def adjustmentsJS := letters "function offset(n) {
    return n - 1n;
}
function offset_ensures(n, out) {
    return out === n;
}
export function adjust(n) {
    return 1n + offset(n);
}
function adjust_ensures(n, out) {
    return out === n;
}
"

private def taxesTS := letters "export * as localTax from \"./adjustments.js\";
"
private def taxesJS := letters "export * as localTax from \"./adjustments.js\";
"

private def invoiceTS := letters "import { localTax } from \"./taxes.js\";

export function total(x: bigint): bigint {
    return 2n + localTax.adjust(x);
}

function total_ensures(x: bigint, result: bigint): boolean {
    return result === x + 3n;
}
"
private def invoiceJS := letters "import { localTax } from \"./taxes.js\";
export function total(x) {
    return 2n + localTax.adjust(x);
}
function total_ensures(x, result) {
    return result === x + 3n;
}
"

private def barrelTS : Sources := [(letters "amounts",amountsTS),(letters "tools",toolsTS),
  (letters "bundle",bundleTS)]
private def barrelJS : Sources := [(letters "amounts",amountsJS),(letters "tools",toolsJS),
  (letters "bundle",bundleJS)]
private def goodTS : Sources := barrelTS ++ [(letters "shop",shopTS)]
private def goodJS : Sources := barrelJS ++ [(letters "shop",shopJS)]
private def badTS : Sources := [(letters "adjustments",adjustmentsTS),(letters "taxes",taxesTS),
  (letters "invoice",invoiceTS)]
private def badJS : Sources := [(letters "adjustments",adjustmentsJS),(letters "taxes",taxesJS),
  (letters "invoice",invoiceJS)]

private def observations (f : File) := (f.names,f.main,f.verdicts)

private theorem diamond : (readPair goodTS goodJS).map observations = some
    (["amounts.ts.Money.add","amounts.ts.Money.twice","amounts.ts.fee","tools.ts.Rates.bump",
       "shop.ts.charge","shop.ts.main"].map letters,some 42,[none,none,none,none,none,none]) := by
  decide +kernel

example : ∃ f, Corresponds goodTS goodJS f ∧ ProgramCorrect goodTS goodJS ∧
    Observed f [letters "main"] [] 42 := by
  obtain ⟨f,parsed,obs⟩ := Option.map_eq_some_iff.mp diamond
  have h := readPair_iff.mp parsed
  exact ⟨f,h,h.allProved (congrArg (fun p => p.2.2.all Option.isNone) obs),
    h.main_returns (congrArg (fun p => p.2.1) obs)⟩

-- An export-only file may be the entry itself. Neither route copies
-- the implementation nor exposes the private predicate.
private def probe (f : File) :=
  (f.names.length,f.decideAll,f.invoke (["tools","money","Money","twice"].map letters) [21],
    f.invoke (["price","fee"].map letters) [40],
    f.invoke (["tools","money","Money","twice_ensures"].map letters) [21,42])

example : (readPair barrelTS barrelJS).map probe = some (4,true,some 42,some 42,none) := by
  decide +kernel

private def hidden : Witness := ⟨letters "adjustments.ts.offset",[0],-1,0⟩
private def exported : Witness := ⟨letters "invoice.ts.total",[0],2,3⟩

private theorem faults : (readPair badTS badJS).map File.verdicts =
    some [some hidden,none,some exported] := by decide +kernel

example : ∃ f, CounterexampleAt badTS badJS f 0 hidden ∧ CorrectAt badTS badJS f 1 ∧
    CounterexampleAt badTS badJS f 2 exported ∧ ¬ProgramCorrect badTS badJS := by
  obtain ⟨f,ok,obs⟩ := Option.map_eq_some_iff.mp faults
  have pair := readPair_iff.mp ok
  have bad : f.verdicts[0]? = some (some hidden) := by rw [obs]; rfl
  exact ⟨f,pair.exposesAt bad,pair.correctAt (by rw [obs]; rfl),
    pair.exposesAt (by rw [obs]; rfl),pair.refutedProgram bad⟩

private def leaf (typed : Bool) : Ident × List Nat :=
  (letters "a",letters (if typed then
      "export function id(x:bigint):bigint{return x;}
       function id_ensures(x:bigint,r:bigint):boolean{return r===x;}"
    else "export function id(x){return x;} function id_ensures(x,r){return r===x;}"))

private def client (typed : Bool) (head expression : String) : Ident × List Nat :=
  (letters "b",letters (head ++ (if typed then
    "export function use(y:bigint):bigint{return " ++ expression ++ ";}
     function use_ensures(y:bigint,r:bigint):boolean{return r===y;}"
    else "export function use(y){return " ++ expression ++ ";}
     function use_ensures(y,r){return r===y;}")))

private def accepts (head expr : String) :=
  (readPair [leaf true,client true head expr] [leaf false,client false head expr]).isSome

example : accepts "import * as ns from './a.js';" "ns.id(y)" = true := by decide +kernel
example : accepts "import {id as localId,} from './a.js';" "localId(y)" = true := by decide +kernel
example : accepts "export * as ns from './a.js';" "ns.id(y)" = false := by decide +kernel
example : accepts "export * as ns from './a.js';" "y" = true := by decide +kernel
example : accepts "export * as use from './a.js';" "y" = false := by decide +kernel
example : accepts "import {id} from './a.js';" "id(y)" = true := by decide +kernel
example : accepts "import {absent} from './a.js';" "y" = false := by decide +kernel
example : accepts "import * as ns from './a.js';" "ns.absent(y)" = false := by decide +kernel
example : accepts "import * as ns from './a.js';" "ns(y)" = false := by decide +kernel
example : accepts "import * as y from './a.js';" "y.id(y)" = false := by decide +kernel
example : accepts "import {id, id} from './a.js';" "id(y)" = false := by decide +kernel
example : accepts "export * as ns from './a.js'; export * as ns from './a.js';" "y" = false := by
  decide +kernel
example : accepts "export * from './a.js';" "y" = false := by decide +kernel
example : accepts "export * as ns from '../a.js';" "y" = false := by decide +kernel
example : accepts "export * as ns from './missing.js';" "y" = false := by decide +kernel

private def bridge (x y : String) : Ident × List Nat :=
  (letters x,letters ("export * as ns from './" ++ y ++ ".js';"))

example : readPair [leaf true,bridge "b" "a"] [leaf false,bridge "b" "b"] = none := by decide +kernel
example : readPair [bridge "b" "a",leaf true] [bridge "b" "a",leaf false] = none := by decide +kernel
example : readPair [bridge "a" "b",bridge "b" "a"] [bridge "a" "b",bridge "b" "a"] = none := by
  decide +kernel
example : readPair [leaf true,leaf true] [leaf false,leaf false] = none := by decide +kernel

end ECMA.Namespaces.Export
