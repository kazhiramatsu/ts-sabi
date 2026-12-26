// String-only substitutions preserve every UTF-16 code unit.
export function echo(text: string): string {
    return `${text}`;
}

function echo_ensures(text: string, result: string): boolean {
    return result === text;
}

export const concatEmpty = (text: string): string => text.concat("", "");
function concatEmpty_ensures(text: string, result: string): boolean {
    return result === text;
}

export function status(on: boolean): string {
    return `[${on ? "on" : "off"}] ${on ? "Y" : "N"}`;
}

function status_ensures(on: boolean, result: string): boolean {
    return result === (on ? "[on] Y" : "[off] N");
}

export function escaped(): string {
    return `\${literal}\n\uD800`.concat("\uDC00", "!");
}

function escaped_ensures(result: string): boolean {
    return result === "${literal}\n\uD800\uDC00!";
}
