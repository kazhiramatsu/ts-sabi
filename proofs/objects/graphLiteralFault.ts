export function detach(x: bigint): bigint {
    const pair = { head: { n: x }, rest: { n: x + 1n } };
    const { head: saved, ...tail } = pair;
    let { rest: target } = tail;
    const history = [target, saved];
    target = saved;
    history[0].n += x;
    return target.n;
}

function detach_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x;
}
