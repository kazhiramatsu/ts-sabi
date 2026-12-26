export function check(x: bigint): Promise<bigint> {
    return Promise.resolve(x).then(y => {
        if (y > 340282366920938463463374607431768211456n) {
            throw -y;
        }
        return y;
    });
}

function check_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}
