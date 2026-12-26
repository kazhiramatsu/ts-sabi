import NamespaceProgram

namespace ECMA.Namespaces
open Source

set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

private def moneyTS := letters "namespace Money {
    export function add(left: bigint, right: bigint): bigint {
        return left + right;
    }

    function add_ensures(x: bigint, y: bigint, result: bigint): boolean {
        return result === y + x;
    }

    export function twice(x: bigint): bigint {
        return add(x, x);
    }

    function twice_ensures(n: bigint, result: bigint): boolean {
        return result === 2n * n;
    }
}

export function main(): bigint {
    return Money.twice(21n);
}

function main_ensures(result: bigint): boolean {
    return result === 42n;
}
"
private def moneyJS := letters "var Money;
(function (Money) {
    function add(left, right) {
        return left + right;
    }
    Money.add = add;
    function add_ensures(x, y, result) {
        return result === y + x;
    }
    function twice(x) {
        return add(x, x);
    }
    Money.twice = twice;
    function twice_ensures(n, result) {
        return result === 2n * n;
    }
})(Money || (Money = {}));
export function main() {
    return Money.twice(21n);
}
function main_ensures(result) {
    return result === 42n;
}
"

private def nestedTS := letters "export namespace Billing {
    function discount(x: bigint): bigint {
        return x - 2n;
    }

    function discount_ensures(x: bigint, result: bigint): boolean {
        return result === x + (-2n);
    }

    export namespace US {
        export function fee(x: bigint): bigint {
            return x + 1n;
        }

        function fee_ensures(x: bigint, result: bigint): boolean {
            return result === 1n + x;
        }
    }

    export namespace EU {
        export function fee(x: bigint): bigint {
            return discount(3n * x);
        }

        function fee_ensures(x: bigint, result: bigint): boolean {
            return result === x + x + x - 2n;
        }
    }

    export function total(x: bigint): bigint {
        return US.fee(x) + EU.fee(x);
    }

    function total_ensures(x: bigint, result: bigint): boolean {
        return result === x * 4n - 1n;
    }
}

export function invoice(price: bigint): bigint {
    return Billing.total(price) + Billing.US.fee(price);
}

function invoice_ensures(x: bigint, result: bigint): boolean {
    return result === 5n * x;
}
"
private def nestedJS := letters "export var Billing;
(function (Billing) {
    function discount(x) {
        return x - 2n;
    }
    function discount_ensures(x, result) {
        return result === x + (-2n);
    }
    let US;
    (function (US) {
        function fee(x) {
            return x + 1n;
        }
        US.fee = fee;
        function fee_ensures(x, result) {
            return result === 1n + x;
        }
    })(US = Billing.US || (Billing.US = {}));
    let EU;
    (function (EU) {
        function fee(x) {
            return discount(3n * x);
        }
        EU.fee = fee;
        function fee_ensures(x, result) {
            return result === x + x + x - 2n;
        }
    })(EU = Billing.EU || (Billing.EU = {}));
    function total(x) {
        return US.fee(x) + EU.fee(x);
    }
    Billing.total = total;
    function total_ensures(x, result) {
        return result === x * 4n - 1n;
    }
})(Billing || (Billing = {}));
export function invoice(price) {
    return Billing.total(price) + Billing.US.fee(price);
}
function invoice_ensures(x, result) {
    return result === 5n * x;
}
"

private def dottedTS := letters "namespace Billing.Price.Cents {
    export function multiply(x: bigint, y: bigint, z: bigint): bigint {
        return x * (y + z);
    }

    function multiply_ensures(x: bigint, y: bigint, z: bigint, out: bigint): boolean {
        return out === x * y + z * x;
    }
}

export function amount(a: bigint, b: bigint): bigint {
    return Billing.Price.Cents.multiply(a + b, a, -b);
}

function amount_ensures(a: bigint, b: bigint, result: bigint): boolean {
    return result === a * a - b * b;
}
"
private def dottedJS := letters "var Billing;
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
export function amount(a, b) {
    return Billing.Price.Cents.multiply(a + b, a, -b);
}
function amount_ensures(a, b, result) {
    return result === a * a - b * b;
}
"

private def privateFaultTS := letters "namespace Ledger {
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
}

export function main(): bigint {
    return Ledger.sum(40n);
}

function main_ensures(result: bigint): boolean {
    return result === 42n;
}
"
private def privateFaultJS := letters "var Ledger;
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
})(Ledger || (Ledger = {}));
export function main() {
    return Ledger.sum(40n);
}
function main_ensures(result) {
    return result === 42n;
}
"

private def mainFaultTS := letters "namespace Scale {
    export function twice(n: bigint): bigint {
        return n + n;
    }

    function twice_ensures(n: bigint, out: bigint): boolean {
        return out === 2n * n;
    }
}

export function main(): bigint {
    return Scale.twice(20n);
}

function main_ensures(result: bigint): boolean {
    return result === 42n;
}
"
private def mainFaultJS := letters "var Scale;
(function (Scale) {
    function twice(n) {
        return n + n;
    }
    Scale.twice = twice;
    function twice_ensures(n, out) {
        return out === 2n * n;
    }
})(Scale || (Scale = {}));
export function main() {
    return Scale.twice(20n);
}
function main_ensures(result) {
    return result === 42n;
}
"

private def gridFaultTS := letters "namespace Algebra {
    export function pair(x: bigint): bigint {
        return x * (x - 1n);
    }

    function pair_ensures(x: bigint, out: bigint): boolean {
        return out === x * x - x;
    }
}

export function compare(x: bigint, y: bigint): bigint {
    return Algebra.pair(x) * Algebra.pair(y) * (y - 2n);
}

function compare_ensures(x: bigint, y: bigint, result: bigint): boolean {
    return result === 0n;
}
"
private def gridFaultJS := letters "var Algebra;
(function (Algebra) {
    function pair(x) {
        return x * (x - 1n);
    }
    Algebra.pair = pair;
    function pair_ensures(x, out) {
        return out === x * x - x;
    }
})(Algebra || (Algebra = {}));
export function compare(x, y) {
    return Algebra.pair(x) * Algebra.pair(y) * (y - 2n);
}
function compare_ensures(x, y, result) {
    return result === 0n;
}
"

private theorem money_case : ProgramCorrect moneyTS moneyJS := by
  exact decide_pair_iff.mp (by decide +kernel)

example : (readPair moneyTS moneyJS).map File.names =
    some (["Money.add","Money.twice","main"].map letters) := by decide +kernel

private theorem nested_case : ProgramCorrect nestedTS nestedJS := by
  exact decide_pair_iff.mp (by decide +kernel)

example : (readPair nestedTS nestedJS).map File.names =
    some (["Billing.discount","Billing.US.fee","Billing.EU.fee","Billing.total","invoice"].map letters) := by decide +kernel

private theorem dotted_case : ProgramCorrect dottedTS dottedJS := by
  exact decide_pair_iff.mp (by decide +kernel)

example : (readPair dottedTS dottedJS).map File.names =
    some (["Billing.Price.Cents.multiply","amount"].map letters) := by decide +kernel

example : (readPair moneyTS moneyJS).bind File.main = some 42 := by decide +kernel

-- A correct external result does not excuse a false internal contract.
example : (readPair privateFaultTS privateFaultJS).bind File.main = some 42 := by decide +kernel

example : ∃ f, readPair privateFaultTS privateFaultJS = some f ∧
    Failure privateFaultTS privateFaultJS f ⟨letters "Ledger.hidden",[0,1],-1,0⟩ := by
  exact failure_pair (by decide +kernel)

example : ∃ f, readPair mainFaultTS mainFaultJS = some f ∧
    Failure mainFaultTS mainFaultJS f ⟨letters "main",[],40,42⟩ := by
  exact failure_pair (by decide +kernel)

example : ∃ f, readPair gridFaultTS gridFaultJS = some f ∧
    Failure gridFaultTS gridFaultJS f ⟨letters "compare",[2,3],12,0⟩ := by
  exact failure_pair (by decide +kernel)


private def manyFaultsTS := letters "namespace Money {
    export function add(left: bigint, right: bigint): bigint {
        return left + right + 1n;
    }

    function add_ensures(x: bigint, y: bigint, result: bigint): boolean {
        return result === y + x;
    }

    export function twice(x: bigint): bigint {
        return add(x, x);
    }

    function twice_ensures(n: bigint, result: bigint): boolean {
        return result === 2n * n + 1n;
    }
}

export function main(): bigint {
    return Money.twice(21n);
}

function main_ensures(result: bigint): boolean {
    return result === 42n;
}
"
private def manyFaultsJS := letters "var Money;
(function (Money) {
    function add(left, right) {
        return left + right + 1n;
    }
    Money.add = add;
    function add_ensures(x, y, result) {
        return result === y + x;
    }
    function twice(x) {
        return add(x, x);
    }
    Money.twice = twice;
    function twice_ensures(n, result) {
        return result === 2n * n + 1n;
    }
})(Money || (Money = {}));
export function main() {
    return Money.twice(21n);
}
function main_ensures(result) {
    return result === 42n;
}
"

private def mixed : File := (readPair manyFaultsTS manyFaultsJS).get (by decide +kernel)

private theorem mixed_pair : Corresponds manyFaultsTS manyFaultsJS mixed :=
  readPair_iff.mp (Option.some_get _).symm

private def first : Witness := ⟨letters "Money.add",[0,0],1,0⟩
private def finalResult : Witness := ⟨letters "main",[],43,42⟩

example : mixed.names = [letters "Money.add",letters "Money.twice",letters "main"] := by rfl'

example : mixed.ValidVerdicts [some first,none,some finalResult] :=
  mixed_pair.verdicts _ (by rfl')

example : CounterexampleAt manyFaultsTS manyFaultsJS mixed 0 first :=
  mixed_pair.exposesAt (by rfl')

example : ¬ CorrectAt manyFaultsTS manyFaultsJS mixed 0 :=
  mixed_pair.refutedAt (w := first) (by rfl')

example : CorrectAt manyFaultsTS manyFaultsJS mixed 1 :=
  mixed_pair.correctAt (by rfl')

example : CounterexampleAt manyFaultsTS manyFaultsJS mixed 2 finalResult :=
  mixed_pair.exposesAt (by rfl')

example : ¬ ProgramCorrect manyFaultsTS manyFaultsJS :=
  mixed_pair.refutedProgram (i := 2) (w := finalResult) (by rfl')

end ECMA.Namespaces
