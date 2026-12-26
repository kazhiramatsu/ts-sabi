import * as api from "./bundle.js";
import { money as units, Rates } from "./tools.js";
import { fee as tax } from "./amounts.js";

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
