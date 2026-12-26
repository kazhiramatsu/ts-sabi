// A wrong contract and two native-capacity failures.
export function spelling(on: boolean): string {
    return `<${on ? "on" : "off"}>`;
}

function spelling_ensures(on: boolean, result: string): boolean {
    return result === (on ? "<on>" : "<of>");
}

export function overflow(text: string): string {
    return `${text}!`;
}

function overflow_ensures(text: string, result: string): boolean {
    return true;
}

export function append(text: string): string {
    return text.concat("", "!");
}

function append_ensures(text: string, result: string): boolean {
    return true;
}
