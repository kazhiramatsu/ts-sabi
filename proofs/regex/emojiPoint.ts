export function emojiPoint(text: string): boolean {
    return /^😀+$/u.test(text);
}

function emojiPoint_ensures(input: string, result: boolean): boolean {
    return result === /^(?:\uD83D\uDE00)+$/.test(input);
}
