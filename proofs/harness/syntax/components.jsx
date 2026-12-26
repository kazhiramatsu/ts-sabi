/** @jsxImportSource ui */
export const List = ({ children, ...attrs }) => (
    <section {...attrs}>
        <h2>Items</h2>
        {children.map(child => <div key={child.id}>{child.label}</div>)}
    </section>
);
