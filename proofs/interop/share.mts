function unit(groups: bigint): bigint {
    return 84n / groups;
}

export function share(groups: bigint): bigint {
    return groups && unit(groups);
}
