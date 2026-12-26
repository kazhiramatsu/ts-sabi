type EventName<T extends string> = `on:${T}!`;
type Payload<T> = T extends `on:${infer K}!` ? K : never;

export type check_actual = [Payload<EventName<"id" | "📦">>, "id"];
export type check_overlap = ["ab" extends `a${infer X}ab` ? X : never, never];
type Tag<T extends "id" | "name"> = `on:${T}!`;
export type Tag_ensures<T extends "id" | "name"> = `on:${T}`;
