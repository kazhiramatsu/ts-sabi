type Kind = "Open" | "Close";
type Handler = `on${Kind}`;
type Path = `${"src" | "lib"}/${"a" | "b"}.ts`;
type Letter = `\u{1F331}${"x" | "y"}`;
type Mark = `#`;
type Doubled = `${"" | "a"}${"" | "a"}`;

export function handler(kind: Kind): Handler {
    return `on${kind}`;
}
function handler_ensures(kind: Kind, result: "onClose" | "onOpen"): boolean {
    return result === (kind === "Open" ? "onOpen" : "onClose");
}

export function source(path: Path): boolean {
    return path === "src/a.ts" || path === "src/b.ts";
}
function source_ensures(path: Path, result: boolean): boolean {
    return result === (path !== "lib/a.ts" && path !== "lib/b.ts");
}

export function labeled(label: Letter): Mark {
    return "#";
}
function labeled_ensures(label: "🌱x" | "🌱y", result: "#"): boolean {
    return label.length === 3 && result === "#";
}

export function doubled(key: Doubled): boolean {
    return key === "aa";
}
function doubled_ensures(key: "" | "a" | "aa", result: boolean): boolean {
    return result === (key.length === 2);
}
