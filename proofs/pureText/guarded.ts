export function nonempty(text: string | null): boolean {
    return text !== null && text.length > 0;
}

function nonempty_ensures(text: string | null, result: boolean): boolean {
    return result === !(text === null || text.length === 0);
}
