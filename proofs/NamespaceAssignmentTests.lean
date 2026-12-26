import NamespaceAssignment

namespace ECMA.Namespaces.Assignment
open Source

set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

private def moneyTS := letters "namespace Money {
    export function add(left: bigint, right: bigint): bigint {
        return left + right;
    }

    function add_ensures(a: bigint, b: bigint, out: bigint): boolean {
        return out === b + a;
    }

    export function main(): bigint {
        return add(20n, 22n);
    }

    function main_ensures(out: bigint): boolean {
        return out === 42n;
    }
}

export = Money;
"
private def moneyJS := letters "\"use strict\";
var Money;
(function (Money) {
    function add(left, right) {
        return left + right;
    }
    Money.add = add;
    function add_ensures(a, b, out) {
        return out === b + a;
    }
    function main() {
        return add(20n, 22n);
    }
    Money.main = main;
    function main_ensures(out) {
        return out === 42n;
    }
})(Money || (Money = {}));
module.exports = Money;
"

private def answerTS := letters "function answer(): bigint {
    return 6n * 7n;
}

function answer_ensures(out: bigint): boolean {
    return out === 42n;
}

export = answer;
"
private def answerJS := letters "\"use strict\";
function answer() {
    return 6n * 7n;
}
function answer_ensures(out) {
    return out === 42n;
}
module.exports = answer;
"

private def memberTS := letters "namespace Money {
    export function add(left: bigint, right: bigint): bigint {
        return left + right;
    }

    function add_ensures(x: bigint, y: bigint, result: bigint): boolean {
        return result === y + x;
    }
}

namespace Money {
    export function twice(x: bigint): bigint {
        return add(x, x);
    }

    function twice_ensures(n: bigint, result: bigint): boolean {
        return result === 2n * n;
    }
}

export = Money.twice;
"
private def memberJS := letters "\"use strict\";
var Money;
(function (Money) {
    function add(left, right) {
        return left + right;
    }
    Money.add = add;
    function add_ensures(x, y, result) {
        return result === y + x;
    }
})(Money || (Money = {}));
(function (Money) {
    function twice(x) {
        return Money.add(x, x);
    }
    Money.twice = twice;
    function twice_ensures(n, result) {
        return result === 2n * n;
    }
})(Money || (Money = {}));
module.exports = Money.twice;
"

private def subpathTS := letters "namespace Billing.Price.Cents {
    export function multiply(x: bigint, y: bigint, z: bigint): bigint {
        return x * (y + z);
    }

    function multiply_ensures(x: bigint, y: bigint, z: bigint, out: bigint): boolean {
        return out === x * y + z * x;
    }
}

export = Billing.Price;
"
private def subpathJS := letters "\"use strict\";
var Billing;
(function (Billing) {
    var Price;
    (function (Price) {
        var Cents;
        (function (Cents) {
            function multiply(x, y, z) {
                return x * (y + z);
            }
            Cents.multiply = multiply;
            function multiply_ensures(x, y, z, out) {
                return out === x * y + z * x;
            }
        })(Cents = Price.Cents || (Price.Cents = {}));
    })(Price = Billing.Price || (Billing.Price = {}));
})(Billing || (Billing = {}));
module.exports = Billing.Price;
"

private def classApiTS := letters "class Money {
    static add(left: bigint, right: bigint): bigint {
        return left + right;
    }

    static add_ensures(x: bigint, y: bigint, result: bigint): boolean {
        return result === y + x;
    }
}

namespace Money {
    export function twice(x: bigint): bigint {
        return Money.add(x, x);
    }

    function twice_ensures(n: bigint, result: bigint): boolean {
        return result === 2n * n;
    }
}

export = Money;
"
private def classApiJS := letters "\"use strict\";
class Money {
    static add(left, right) {
        return left + right;
    }
    static add_ensures(x, y, result) {
        return result === y + x;
    }
}
(function (Money) {
    function twice(x) {
        return Money.add(x, x);
    }
    Money.twice = twice;
    function twice_ensures(n, result) {
        return result === 2n * n;
    }
})(Money || (Money = {}));
module.exports = Money;
"

private def hiddenFaultTS := letters "namespace Ledger {
    function hidden(a: bigint, b: bigint): bigint {
        return a * b - b;
    }

    function hidden_ensures(x: bigint, y: bigint, result: bigint): boolean {
        return result === x * y;
    }

    export function sum(x: bigint): bigint {
        return x + hidden(x, 0n) + 2n;
    }

    function sum_ensures(a: bigint, result: bigint): boolean {
        return result === a + 2n;
    }

    export function main(): bigint {
        return sum(40n);
    }

    function main_ensures(result: bigint): boolean {
        return result === 42n;
    }
}

export = Ledger;
"
private def hiddenFaultJS := letters "\"use strict\";
var Ledger;
(function (Ledger) {
    function hidden(a, b) {
        return a * b - b;
    }
    function hidden_ensures(x, y, result) {
        return result === x * y;
    }
    function sum(x) {
        return x + hidden(x, 0n) + 2n;
    }
    Ledger.sum = sum;
    function sum_ensures(a, result) {
        return result === a + 2n;
    }
    function main() {
        return sum(40n);
    }
    Ledger.main = main;
    function main_ensures(result) {
        return result === 42n;
    }
})(Ledger || (Ledger = {}));
module.exports = Ledger;
"

private def tripleFaultTS := letters "function triple(n: bigint): bigint {
    return n + n;
}

function triple_ensures(n: bigint, result: bigint): boolean {
    return result === n * 3n;
}

export = triple;
"
private def tripleFaultJS := letters "\"use strict\";
function triple(n) {
    return n + n;
}
function triple_ensures(n, result) {
    return result === n * 3n;
}
module.exports = triple;
"

private theorem money_case : ProgramCorrect moneyTS moneyJS := by
  exact decide_pair_iff.mp (by decide +kernel)

private theorem answer_case : ProgramCorrect answerTS answerJS := by
  exact decide_pair_iff.mp (by decide +kernel)

private theorem member_case : ProgramCorrect memberTS memberJS := by
  exact decide_pair_iff.mp (by decide +kernel)

private theorem subpath_case : ProgramCorrect subpathTS subpathJS := by
  exact decide_pair_iff.mp (by decide +kernel)

private theorem classApi_case : ProgramCorrect classApiTS classApiJS := by
  exact decide_pair_iff.mp (by decide +kernel)

example : (readPair moneyTS moneyJS).bind File.main = some 42 := by decide +kernel
example : (readPair answerTS answerJS).bind File.main = some 42 := by decide +kernel
example : (readPair memberTS memberJS).bind File.main = none := by decide +kernel
example : (readPair memberTS memberJS).map (fun f => f.path) =
    some [letters "Money",letters "twice"] := by decide +kernel

example : (readPair memberTS memberJS).bind (fun f => f.invoke [] [-3]) =
    some (-6) := by decide +kernel
example : (readPair subpathTS subpathJS).bind
    (fun f => f.invoke [letters "Cents",letters "multiply"] [7,5,1]) = some 42 := by decide +kernel
example : (readPair classApiTS classApiJS).bind
    (fun f => f.invoke [letters "twice"] [21]) = some 42 := by decide +kernel
example : (readPair hiddenFaultTS hiddenFaultJS).bind
    (fun f => f.invoke [letters "hidden"] [0,1]) = none := by decide +kernel
example : (readPair hiddenFaultTS hiddenFaultJS).bind File.main = some 42 := by decide +kernel

example : ∃ f, readPair hiddenFaultTS hiddenFaultJS = some f ∧
    Failure hiddenFaultTS hiddenFaultJS f ⟨letters "Ledger.hidden",[0,1],-1,0⟩ := by
  exact failure_pair (by decide +kernel)

example : ∃ f, readPair tripleFaultTS tripleFaultJS = some f ∧
    Failure tripleFaultTS tripleFaultJS f ⟨letters "triple",[1],2,3⟩ := by
  exact failure_pair (by decide +kernel)

private def body := "function answer(){return 6n * 7n;}
function answer_ensures(out){return out === 42n;}"
private def js (last : String) := letters ("\"use strict\";" ++ body ++ last)

example : (readPair answerTS (js "module.exports = answer;")).isSome = true := by decide +kernel
example : readPair answerTS (letters (body ++ "module.exports = answer;")) = none := by decide +kernel
example : ["exports = answer;", "module.exports = answer_ensures;",
    "module.exports = other;", "module.exports = answer();", "module.exports = answer.x;",
    "module.exports = answer; module.exports = answer;", "module.exports = answer; answer();",
    "module.other = answer;", "module['exports'] = answer;", "module.exports = answer"
  ].all (fun tail => (readPair answerTS (js tail)).isNone) = true := by decide +kernel

-- Neither a private member nor the predicate can be the assigned value.
private def validTarget (target : String) (tag : String := "Box") : Bool :=
  let ts := letters ("namespace " ++ tag ++ " {
    function a(): bigint { return 1n; }
    function a_ensures(y: bigint): boolean { return y === 1n; }
    export function b(): bigint { return a(); }
    function b_ensures(y: bigint): boolean { return y === 1n; }
  } export = " ++ target ++ ";")
  let out := letters ("\"use strict\"; var " ++ tag ++ "; (function(" ++ tag ++ ") {
    function a(){ return 1n; } function a_ensures(y){ return y === 1n; }
    function b(){ return a(); } " ++ tag ++ ".b = b; function b_ensures(y){ return y === 1n; }
  })(" ++ tag ++ " || (" ++ tag ++ " = {})); module.exports = " ++ target ++ ";")
  (readPair ts out).isSome

example : validTarget "Box.b" = true := by decide +kernel
example : validTarget "Box.a" = false := by decide +kernel
example : validTarget "Box.b_ensures" = false := by decide +kernel
example : validTarget "__filename" "__filename" = false := by decide +kernel
example : validTarget "__dirname" "__dirname" = false := by decide +kernel

end ECMA.Namespaces.Assignment
