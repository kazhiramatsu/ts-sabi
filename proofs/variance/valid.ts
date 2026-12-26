export interface Source<out T> {
    readonly value: T;
    read: () => T;
}

export type Sink<in T> = (value: T) => void;

export type Convert<in Input, out Output> = (x: Input) => Output;

export interface Cell<in out T> {
    readonly read: () => T;
    readonly write: (value: T) => void;
}

export type Subscribe<out T> = (listener: (value: T) => void) => void;
export type Fixed<in out T> = { readonly value: T };
export type Phantom<in T> = { readonly T: number };
