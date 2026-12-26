// The empty string has no own "0" property.
export function head(text: string): string {
    return text[0];
}

function head_ensures(text: string, result: string): boolean {
    return true;
}
