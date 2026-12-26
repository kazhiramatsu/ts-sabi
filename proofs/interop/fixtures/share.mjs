function unit(groups) {
    return 84n / groups;
}
export function share(groups) {
    return groups && unit(groups);
}
