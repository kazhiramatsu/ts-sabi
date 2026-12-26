export function echo(text: string): string {
    return String.raw`${text}`;
}
function echo_ensures(text: string, result: string): boolean {
    return result === text;
}

export function path(mode: boolean): string {
    return String.raw`C:\\${mode ? "tmp" : "src"}\u0041${mode ? "!" : "?"}`;
}
function path_ensures(mode: boolean, result: string): boolean {
    return result === (mode ? "C:\\\\tmp\\u0041!" : "C:\\\\src\\u0041?");
}

export function escapes(): string {
    return String.raw`\n\xGG\${literal}\``;
}
function escapes_ensures(result: string): boolean {
    return result === "\\n\\xGG\\${literal}\\`";
}
