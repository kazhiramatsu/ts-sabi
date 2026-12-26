import NamespaceProject

namespace ECMA.Namespaces.Project
open Source

set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

private def amountsTS := letters "namespace Money {
    export function add(x: bigint, y: bigint): bigint {
        return x + y;
    }

    function add_ensures(a: bigint, b: bigint, out: bigint): boolean {
        return out === b + a;
    }
}

export = Money;
"
private def amountsJS := letters "\"use strict\";
var Money;
(function (Money) {
    function add(x, y) {
        return x + y;
    }
    Money.add = add;
    function add_ensures(a, b, out) {
        return out === b + a;
    }
})(Money || (Money = {}));
module.exports = Money;
"

private def doubleTS := letters "import Amounts = require(\"./amounts.js\");

function twice(x: bigint): bigint {
    return Amounts.add(x, x);
}

function twice_ensures(x: bigint, out: bigint): boolean {
    return out === 2n * x;
}

export = twice;
"
private def doubleJS := letters "\"use strict\";
const Amounts = require(\"./amounts.js\");
function twice(x) {
    return Amounts.add(x, x);
}
function twice_ensures(x, out) {
    return out === 2n * x;
}
module.exports = twice;
"

private def appTS := letters "import Price = require(\"./amounts.js\");
import twice = require(\"./double.js\");

namespace Money {
    function increment(x: bigint): bigint {
        return Price.add(x, 1n);
    }

    function increment_ensures(x: bigint, out: bigint): boolean {
        return out === 1n + x;
    }

    export function charge(x: bigint): bigint {
        return twice(increment(x));
    }

    function charge_ensures(x: bigint, out: bigint): boolean {
        return out === 2n * x + 2n;
    }

    export function main(): bigint {
        return charge(20n);
    }

    function main_ensures(out: bigint): boolean {
        return out === 42n;
    }
}

export = Money;
"
private def appJS := letters "\"use strict\";
const Price = require(\"./amounts.js\");
const twice = require(\"./double.js\");
var Money;
(function (Money) {
    function increment(x) {
        return Price.add(x, 1n);
    }
    function increment_ensures(x, out) {
        return out === 1n + x;
    }
    function charge(x) {
        return twice(increment(x));
    }
    Money.charge = charge;
    function charge_ensures(x, out) {
        return out === 2n * x + 2n;
    }
    function main() {
        return charge(20n);
    }
    Money.main = main;
    function main_ensures(out) {
        return out === 42n;
    }
})(Money || (Money = {}));
module.exports = Money;
"

private def ratesTS := letters "namespace Billing.Tax {
    function offset(n: bigint): bigint {
        return n - 1n;
    }

    function offset_ensures(n: bigint, out: bigint): boolean {
        return out === n;
    }

    export function adjust(n: bigint): bigint {
        return offset(n) + 1n;
    }

    function adjust_ensures(n: bigint, out: bigint): boolean {
        return out === n;
    }
}

export = Billing.Tax;
"
private def ratesJS := letters "\"use strict\";
var Billing;
(function (Billing) {
    var Tax;
    (function (Tax) {
        function offset(n) {
            return n - 1n;
        }
        function offset_ensures(n, out) {
            return out === n;
        }
        function adjust(n) {
            return offset(n) + 1n;
        }
        Tax.adjust = adjust;
        function adjust_ensures(n, out) {
            return out === n;
        }
    })(Tax = Billing.Tax || (Billing.Tax = {}));
})(Billing || (Billing = {}));
module.exports = Billing.Tax;
"

private def billTS := letters "import Tax = require(\"./rates.js\");

function bill(x: bigint): bigint {
    return Tax.adjust(x) + 2n;
}

function bill_ensures(x: bigint, out: bigint): boolean {
    return out === x + 3n;
}

export = bill;
"
private def billJS := letters "\"use strict\";
const Tax = require(\"./rates.js\");
function bill(x) {
    return Tax.adjust(x) + 2n;
}
function bill_ensures(x, out) {
    return out === x + 3n;
}
module.exports = bill;
"

private def goodTS : Sources := [(letters "amounts",amountsTS),(letters "double",doubleTS),(letters "app",appTS)]
private def goodJS : Sources := [(letters "amounts",amountsJS),(letters "double",doubleJS),(letters "app",appJS)]
private def badTS : Sources := [(letters "rates",ratesTS),(letters "bill",billTS)]
private def badJS : Sources := [(letters "rates",ratesJS),(letters "bill",billJS)]

private def observations (f : File) := (f.names,f.main,f.verdicts)

private theorem diamond : (readPair goodTS goodJS).map observations = some
    ([letters "amounts.ts.Money.add",letters "double.ts.twice",letters "app.ts.Money.increment",
      letters "app.ts.Money.charge",letters "app.ts.Money.main"],
      some 42,[none,none,none,none,none]) := by decide +kernel

example : ProgramCorrect goodTS goodJS := by
  obtain ⟨f,ok,obs⟩ := Option.map_eq_some_iff.mp diamond
  have verdicts := congrArg (fun x => x.2.2) obs
  apply (readPair_iff.mp ok).allProved
  exact congrArg (List.all · Option.isNone) verdicts

private def hidden : Witness := ⟨letters "rates.ts.Billing.Tax.offset",[0],-1,0⟩
private def publicFault : Witness := ⟨letters "bill.ts.bill",[0],2,3⟩

private theorem faults : (readPair badTS badJS).map File.verdicts =
    some [some hidden,none,some publicFault] := by decide +kernel

example : ∃ f, CounterexampleAt badTS badJS f 0 hidden ∧ CorrectAt badTS badJS f 1 ∧
    CounterexampleAt badTS badJS f 2 publicFault ∧ ¬ProgramCorrect badTS badJS := by
  obtain ⟨f,ok,obs⟩ := Option.map_eq_some_iff.mp faults
  have pair := readPair_iff.mp ok
  have bad : f.verdicts[0]? = some (some hidden) := by rw [obs]; rfl
  exact ⟨f,pair.exposesAt bad,pair.correctAt (by rw [obs]; rfl),
    pair.exposesAt (by rw [obs]; rfl),pair.refutedProgram bad⟩

-- Paths must be literal sibling requests in both complete files.
private def aliasHeader (typed : Bool) (argument : String) : Bool :=
  let prefixText := if typed then "import" else "const"
  let input := letters (prefixText ++ " P = require(" ++ argument ++ ");")
  ((Reader.tokens input).bind (prelude typed)).any fun p =>
    p.1 == [⟨letters "P",letters "rates"⟩] && p.2.isEmpty

example : [true,false].all (fun typed =>
    aliasHeader typed "'./rates.js'" &&
    ["'../rates.js'","'./rates'","'./rates.ts'","'./dir/rates.js'","'./rates.js?x'",
      "'./ra\\tes.js'","name","'./rates.js', 1"].all fun arg => !(aliasHeader typed arg)) =
    true := by decide +kernel

private def leaf (name : String) (typed : Bool) : Ident × List Nat :=
  let code := if typed then
    "function id(x:bigint):bigint{return x;}
      function id_ensures(x:bigint,r:bigint):boolean{return r===x;} export = id;"
    else "\"use strict\";function id(x){return x;}
      function id_ensures(x,r){return r===x;} module.exports = id;"
  (letters name,letters code)

private def client (name file : String) (typed : Bool) (route := "F") (extra := "") :
    Ident × List Nat :=
  let before := if typed then "import" else "\"use strict\";const"
  let code := if typed then
    "function call(x:bigint):bigint{return " ++ route ++ "(x);}
      function call_ensures(x:bigint,r:bigint):boolean{return r===x;} export = call;"
    else "function call(x){return " ++ route ++ "(x);}
      function call_ensures(x,r){return r===x;} module.exports = call;"
  (letters name,letters (before ++ " F=require('./" ++ file ++ ".js');" ++ extra ++ code))

private def admits (inputs : Bool → Sources) :=
  (readPair (inputs true) (inputs false)).isSome

example : admits (fun t => [leaf "a" t, client "b" "a" t]) = true := by decide +kernel
example : admits (fun t => [leaf "a" t, client "b" "a" t "F.call"]) = false := by decide +kernel
example : admits (fun t => [leaf "a" t, client "b" "a" t "id"]) = false := by decide +kernel
example : admits (fun t => [client "b" "a" t]) = false := by decide +kernel
example : admits (fun t => [client "b" "a" t, leaf "a" t]) = false := by decide +kernel
example : admits (fun t => [client "a" "b" t, client "b" "a" t]) = false := by decide +kernel
example : admits (fun t => [leaf "a" t,leaf "a" t,client "b" "a" t]) = false := by decide +kernel
example : admits (fun t => [leaf "x" t,leaf "a" t,client "b" "a" t]) = false := by decide +kernel
example : admits (fun t => [leaf "a" t,client "b" (if t then "a" else "b") t]) =
    false := by decide +kernel
example : admits (fun t => [leaf "a" t,client "b" "a" t "F"
    (if t then "import F=require('./a.js');" else "const F=require('./a.js');")]) =
    false := by decide +kernel

end ECMA.Namespaces.Project
