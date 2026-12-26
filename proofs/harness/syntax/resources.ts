// Explicit resource management with synchronous and asynchronous cleanup.
async function copy(source: AsyncIterable<string>) {
    using buffer = allocate();
    await using output = await openOutput();
    for await (const item of source) {
        buffer.append(item);
    }
    await output.write(buffer);
}
