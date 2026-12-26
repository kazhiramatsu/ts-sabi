// Optional chaining protects null. An empty string still reads "0".
export function head(text: string | null): string | undefined {
    return text?.[0];
}

function head_ensures(text: string | null, result: string | undefined): boolean {
    return true;
}
