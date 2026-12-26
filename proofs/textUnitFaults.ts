function unsafe(text: string): number {
    return text.charCodeAt(0);
}

function unsafe_ensures(text: string, result: number): boolean {
    return result === result;
}

function backwards(text: string): string {
    return text.charAt(-1);
}

function backwards_ensures(text: string, result: string): boolean {
    return result === text.slice(-1);
}

function tooLarge(): number {
    return "😀".charCodeAt(0);
}

function tooLarge_ensures(result: number): boolean {
    return result === 128512;
}

function trailing(text: string): string {
    return text.charAt(text.length);
}

function trailing_ensures(text: string, result: string): boolean {
    return result === text[text.length];
}

function eager(text: string, positions: readonly number[]): number {
    return text.charCodeAt(positions[0]);
}

function eager_ensures(text: string, positions: readonly number[], result: number): boolean {
    return true;
}
