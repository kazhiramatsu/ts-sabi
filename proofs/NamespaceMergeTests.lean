import NamespaceProgram

namespace ECMA.Namespaces
open Source

set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

private def moneyMergeTS := letters "namespace Money {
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

export function main(): bigint {
    return Money.twice(21n);
}

function main_ensures(result: bigint): boolean {
    return result === 42n;
}
"
private def moneyMergeJS := letters "var Money;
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
export function main() {
    return Money.twice(21n);
}
function main_ensures(result) {
    return result === 42n;
}
"

private def nestedMergeTS := letters "export namespace Shop {
    export namespace Money {
        export function add(left: bigint, right: bigint): bigint {
            return left + right;
        }

        function add_ensures(x: bigint, y: bigint, result: bigint): boolean {
            return result === y + x;
        }
    }
}

export namespace Shop {
    export namespace Money {
        export function twice(x: bigint): bigint {
            return add(x, x);
        }

        function twice_ensures(n: bigint, result: bigint): boolean {
            return result === 2n * n;
        }
    }
}

export function main(): bigint {
    return Shop.Money.twice(21n);
}

function main_ensures(result: bigint): boolean {
    return result === 42n;
}
"
private def nestedMergeJS := letters "export var Shop;
(function (Shop) {
    let Money;
    (function (Money) {
        function add(left, right) {
            return left + right;
        }
        Money.add = add;
        function add_ensures(x, y, result) {
            return result === y + x;
        }
    })(Money = Shop.Money || (Shop.Money = {}));
})(Shop || (Shop = {}));
(function (Shop) {
    let Money;
    (function (Money) {
        function twice(x) {
            return Money.add(x, x);
        }
        Money.twice = twice;
        function twice_ensures(n, result) {
            return result === 2n * n;
        }
    })(Money = Shop.Money || (Shop.Money = {}));
})(Shop || (Shop = {}));
export function main() {
    return Shop.Money.twice(21n);
}
function main_ensures(result) {
    return result === 42n;
}
"

private def classMergeTS := letters "export class Money {
    static add(left: bigint, right: bigint): bigint {
        return left + right;
    }

    static add_ensures(x: bigint, y: bigint, result: bigint): boolean {
        return result === y + x;
    }
}

export namespace Money {
    export function twice(x: bigint): bigint {
        return Money.add(x, x);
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
private def classMergeJS := letters "export class Money {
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
export function main() {
    return Money.twice(21n);
}
function main_ensures(result) {
    return result === 42n;
}
"

private def forwardMergeTS := letters "namespace Store {
    export function use(x: bigint): bigint {
        return Price.twice(x);
    }

    function use_ensures(x: bigint, result: bigint): boolean {
        return result === x + 2n;
    }
}

namespace Store {
    export namespace Price {
        export function twice(x: bigint): bigint {
            return plus(plus(x));
        }

        function twice_ensures(x: bigint, result: bigint): boolean {
            return result === 2n + x;
        }
    }

    export function plus(n: bigint): bigint {
        return n + 1n;
    }

    function plus_ensures(n: bigint, result: bigint): boolean {
        return result === 1n + n;
    }
}

export function main(): bigint {
    return Store.use(40n);
}

function main_ensures(result: bigint): boolean {
    return result === 42n;
}
"
private def forwardMergeJS := letters "var Store;
(function (Store) {
    function use(x) {
        return Store.Price.twice(x);
    }
    Store.use = use;
    function use_ensures(x, result) {
        return result === x + 2n;
    }
})(Store || (Store = {}));
(function (Store) {
    let Price;
    (function (Price) {
        function twice(x) {
            return plus(plus(x));
        }
        Price.twice = twice;
        function twice_ensures(x, result) {
            return result === 2n + x;
        }
    })(Price = Store.Price || (Store.Price = {}));
    function plus(n) {
        return n + 1n;
    }
    Store.plus = plus;
    function plus_ensures(n, result) {
        return result === 1n + n;
    }
})(Store || (Store = {}));
export function main() {
    return Store.use(40n);
}
function main_ensures(result) {
    return result === 42n;
}
"

private def classMergeFaultTS := letters "namespace Rates {
    export class Discount {
        static applyTo(n: bigint): bigint {
            return n - 1n;
        }

        static applyTo_ensures(n: bigint, result: bigint): boolean {
            return result === n - 2n;
        }
    }

    export namespace Discount {
        export function rounded(n: bigint): bigint {
            return Discount.applyTo(n) + 1n;
        }

        function rounded_ensures(n: bigint, result: bigint): boolean {
            return result === n;
        }
    }
}

export function main(): bigint {
    return Rates.Discount.rounded(42n);
}

function main_ensures(result: bigint): boolean {
    return result === 42n;
}
"
private def classMergeFaultJS := letters "var Rates;
(function (Rates) {
    class Discount {
        static applyTo(n) {
            return n - 1n;
        }
        static applyTo_ensures(n, result) {
            return result === n - 2n;
        }
    }
    Rates.Discount = Discount;
    (function (Discount) {
        function rounded(n) {
            return Discount.applyTo(n) + 1n;
        }
        Discount.rounded = rounded;
        function rounded_ensures(n, result) {
            return result === n;
        }
    })(Discount = Rates.Discount || (Rates.Discount = {}));
})(Rates || (Rates = {}));
export function main() {
    return Rates.Discount.rounded(42n);
}
function main_ensures(result) {
    return result === 42n;
}
"

private theorem moneyMerge_case : ProgramCorrect moneyMergeTS moneyMergeJS := by
  exact decide_pair_iff.mp (by decide +kernel)

example : (readPair moneyMergeTS moneyMergeJS).bind File.main = some 42 := by decide +kernel

private theorem nestedMerge_case : ProgramCorrect nestedMergeTS nestedMergeJS := by
  exact decide_pair_iff.mp (by decide +kernel)

example : (readPair nestedMergeTS nestedMergeJS).bind File.main = some 42 := by decide +kernel

private theorem classMerge_case : ProgramCorrect classMergeTS classMergeJS := by
  exact decide_pair_iff.mp (by decide +kernel)

example : (readPair classMergeTS classMergeJS).bind File.main = some 42 := by decide +kernel

private theorem forwardMerge_case : ProgramCorrect forwardMergeTS forwardMergeJS := by
  exact decide_pair_iff.mp (by decide +kernel)

example : (readPair forwardMergeTS forwardMergeJS).bind File.main = some 42 := by decide +kernel

example : (readPair classMergeFaultTS classMergeFaultJS).map File.verdicts =
    some [some ⟨letters "Rates.Discount.applyTo",[0],-1,-2⟩,none,none] := by decide +kernel

example : ∃ f, readPair classMergeFaultTS classMergeFaultJS = some f ∧
    Failure classMergeFaultTS classMergeFaultJS f ⟨letters "Rates.Discount.applyTo",[0],-1,-2⟩ := by
  exact failure_pair (by decide +kernel)

-- An exported function from another namespace block is not a bare
-- lexical name in JavaScript. A missing qualifier would call a different
-- function or throw on an unbound name.
private def directJS := letters "var Money;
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

example : readJS directJS = none := by decide +kernel
example : readPair moneyMergeTS directJS = none := by decide +kernel
example : readPair moneyMergeTS classMergeJS = none := by decide +kernel
example : readPair classMergeTS moneyMergeJS = none := by decide +kernel

private def omittedJS := letters "var Rates;
(function (Rates) {
    class Discount {
        static applyTo(n) {
            return n - 1n;
        }
        static applyTo_ensures(n, result) {
            return result === n - 2n;
        }
    }

    (function (Discount) {
        function rounded(n) {
            return Discount.applyTo(n) + 1n;
        }
        Discount.rounded = rounded;
        function rounded_ensures(n, result) {
            return result === n;
        }
    })(Discount = Rates.Discount || (Rates.Discount = {}));
})(Rates || (Rates = {}));
export function main() {
    return Rates.Discount.rounded(42n);
}
function main_ensures(result) {
    return result === 42n;
}
"

example : readJS omittedJS = none := by decide +kernel

private def check (raw : String) := (readTS (letters raw)).bind build

-- No cross-block private references, prototype data, constructors,
-- field initializers, instance methods, class redefinition or duplicate
-- function publication can supply an unchecked executable body.
example : [
    "namespace N {function a(): bigint {return 1n;}function a_ensures(y: bigint): boolean {return y===1n;}}
     namespace N {export function b(): bigint {return a();}function b_ensures(y: bigint): boolean {return y===1n;}}",
    "namespace N {export function a(): bigint {return 1n;}}
     namespace N {function a_ensures(y: bigint): boolean {return y===1n;}}",
    "namespace N {export function a(): bigint {return 1n;}function a_ensures(y: bigint): boolean {return y===1n;}}
     namespace N {export function a(): bigint {return 2n;}function a_ensures(y: bigint): boolean {return y===2n;}}",
    "class N {} namespace N {export function name(): bigint {return 1n;}
     function name_ensures(y: bigint): boolean {return y===1n;}}",
    "class N {} namespace N {export function prototype(): bigint {return 1n;}
     function prototype_ensures(y: bigint): boolean {return y===1n;}}",
    "class N {f(): bigint {return 1n;}static f_ensures(y: bigint): boolean {return y===1n;}}",
    "class N {constructor(){} static f(): bigint {return 1n;}static f_ensures(y: bigint): boolean {return y===1n;}}",
    "class N {static n = 1n;static f(): bigint {return 1n;}static f_ensures(y: bigint): boolean {return y===1n;}}",
    "class N {} class N {static f(): bigint {return 1n;}static f_ensures(y: bigint): boolean {return y===1n;}}",
    "class N {static f(): bigint {return 1n;}static f_ensures(y: bigint): boolean {return y===1n;}}
     namespace N {export function b(): bigint {return f();}function b_ensures(y: bigint): boolean {return y===1n;}}"
  ].all (fun s => (check s).isNone) = true := by decide +kernel

end ECMA.Namespaces
