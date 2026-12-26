// Even though the implementation never reads an index, the contract
// can run an inherited getter for "0" before it tests the result.
export function copy(text: string): string {
    return text;
}

function copy_ensures(text: string, result: string): boolean {
    return result[0] === text[0] && result === text;
}
