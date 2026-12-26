export interface Listener<out T> {
    push(value: T): void;
    signal(value: T, retry: boolean): T;
}
export interface Apply<in T> {
    handle(value: T): void;
    accept: (value: T) => void;
}
export type Copy<out T> = { copy(value: T): T };
export interface Store<in out T> {
    put(value: T): void;
    readonly get: () => T;
}
export type Mixed<in A, out B, Cache> = {
    transfer(source: A, cache: Cache): B;
    readonly send: (value: A) => B;
    readonly item: Cache;
};
export interface Observer<out T> {
    on(callback: (value: T) => void): void;
    make(build: () => T): void;
}
