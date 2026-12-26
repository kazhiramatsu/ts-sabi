#!/usr/bin/env node
// Script mode allows a with statement.
function scan(rows, options) {
    var count = 0;
    with (options) count = start;
    outer: for (const row of rows) {
        for (const field in row) {
            if (!field) continue;
            else if (row[field] === null) continue outer;
            switch (field) {
                case "stop": break outer;
                case "debug": debugger; break;
                default: count++;
            }
        }
    }
    for (let i = 0; i < count; ++i) rows[i] ??= {};
    while (count > 100) count--;
    do { count += 1; } while (count < 0);
    if (!rows.length) ;
    try {
        if (!Number.isFinite(count)) throw new RangeError("count");
        return count;
    } catch (error) {
        throw error;
    } finally {
        options.end = count;
    }
}
