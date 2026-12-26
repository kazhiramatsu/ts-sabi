function quotient(x) {
    return 42n / x;
}
export function guarded(x) {
    return x && quotient(x);
}
export function eager(x) {
    return x && quotient(x);
}
