// JSX elements, fragments, qualified tag names and namespaced attributes.
export function View<T>({ item, ...props }: { item: T, title?: string }) {
    return <>
        <UI.Panel<T> {...props} active data-id="item" title={props.title}>
            Hello, {String(item)} &amp; friends!
            <svg:path xml:lang="en" />
            <span>  </span>
            <hr />
            {/* reserve space for children */}
        </UI.Panel>
    </>;
}
