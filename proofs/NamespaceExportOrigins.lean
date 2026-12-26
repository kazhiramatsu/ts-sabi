import NamespaceExportDirect

namespace ECMA.Namespaces.Export
open Source

/- Each binding has two independent literal origins. Named imports can
   resolve through re-exports, so the module named by the request and
   the owner of the selected value need not coincide. -/
def Written (typed : Bool) (inputs : Sources) (m : Module) (b : Binding) : Prop :=
  ∃ input ∈ inputs, input.1 = m.name ∧ decode typed input = some m ∧
    ∃ items rest, Reader.tokens input.2 = some items ∧
      prelude items = some (m.bindings, rest) ∧
      Item.quoted (Source.Project.path b.file) ∈ items

structure Inventory (ts js : Sources) (f : File) : Prop where
  typed : f.modules.map Module.name = ts.map Prod.fst
  emitted : f.modules.map Module.name = js.map Prod.fst
  unique : (f.modules.map Module.name).Nodup
  origin : ∀ m ∈ f.modules, m.valid = true ∧
    (∃ s ∈ ts, decode true s = some m) ∧ ∃ s ∈ js, decode false s = some m
  closed : ∀ m ∈ f.modules, ∃ entry, f.modules.getLast? = some entry ∧
    (m = entry ∨ Relation.TransGen (Project.Edge (nodes f.modules)) entry.graphNode m.graphNode) ∧
    ¬ Relation.TransGen (Project.Edge (nodes f.modules)) m.graphNode m.graphNode
  complete : f.tasks.map Task.entry = f.modules.flatMap fun m =>
    (m.table.filter Entry.implementation).map (relocate f.modules m)

def Resolved (ts js : Sources) (f : File) : Prop :=
  ∀ m ∈ f.modules, ∀ b ∈ m.bindings,
    Written true ts m b ∧ Written false js m b ∧
    ∃ dep ∈ f.modules, dep.name = b.file ∧ findModule f.modules b.file = some dep ∧
      rank f.modules dep < rank f.modules m ∧
      (∀ other ∈ f.modules, other.name = b.file → other = dep) ∧
      ∃ ref, Route f.modules dep b.imported.toList ref ∧ ref.owner ∈ f.modules ∧
        rank f.modules ref.owner < rank f.modules m

def Shared (f : File) : Prop :=
  ∀ m ∈ f.modules, ∀ d ∈ f.modules, ∀ a b left right,
    Route f.modules m a left → Route f.modules d b right →
    left.identity = right.identity → left = right ∧
      ∀ tail, select f.modules m (a ++ tail) = select f.modules d (b ++ tail)

variable {ts js : Sources} {f : File}

theorem Corresponds.inventory (h : Corresponds ts js f) : Inventory ts js f :=
  ⟨h.sources.1, h.sources.2.1, h.sources.2.2, fun _ => h.origin, fun _ => h.reachable,
    h.allImplementations⟩

private theorem written_of_decode {typed : Bool} {inputs : Sources} {m : Module} {b : Binding}
    (src : ∃ s ∈ inputs, decode typed s = some m) (used : b ∈ m.bindings) :
    Written typed inputs m b := by
  obtain ⟨input, mem, ok⟩ := src
  obtain ⟨name, _, items, rest, _, tokens, head, _, _⟩ := decode_origin ok
  exact ⟨input, mem, name.symm, ok, items, rest, tokens, head, (prelude_origin head b used).2.1⟩

theorem Corresponds.resolved (h : Corresponds ts js f) : Resolved ts js f := by
  intro m mem b used
  obtain ⟨_, typed, emitted⟩ := h.origin mem
  obtain ⟨_, order⟩ := h.order
  obtain ⟨dep, inside, name, found, prior, unique⟩ := order.dependency mem used
  have available := List.all_eq_true.mp ((Bool.and_eq_true ..).mp (h.linked mem)).1 b used
  obtain ⟨_, ref, chosen, route⟩ := available_iff.mp available
  obtain rfl := Option.some.inj (found.symm.trans chosen)
  obtain ⟨owner, earlier⟩ := route.earlier order inside
  exact ⟨written_of_decode typed used, written_of_decode emitted used,
    dep, inside, name, found, prior, unique, ref, route, owner, Nat.lt_of_le_of_lt earlier prior⟩

theorem Corresponds.identities (h : Corresponds ts js f) : Shared f := by
  intro m hm d hd a b left right p q same
  obtain ⟨_, order⟩ := h.order
  exact ⟨(p.identity_iff order hm hd q).mp same, p.shared order hm hd q same⟩

end ECMA.Namespaces.Export
