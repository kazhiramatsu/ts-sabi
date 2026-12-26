export interface GoodMethod<out T> { put(value: T): void; }
export interface BadField<out T> { put: (value: T) => void; }
export interface BadResult<in T> { roundtrip(value: T): T; }
export type BadMixed<Cache, out Value> = { cache: Cache; write: (s: Value) => void };
export interface BadCallback<in T> { on(callback: (value: T) => void): void; }
