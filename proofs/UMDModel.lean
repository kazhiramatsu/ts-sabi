import NamespaceProgram

/- A UMD declaration names a global alias. It does not install a value.
   This model recognizes one explicit script wrapper with CommonJS,
   AMD and ordinary global publication. The host supplies stable loader
   bindings, writable destinations and an AMD registry with no hooks.
   A factory returns a fresh object containing only selected functions.
   Function bodies use the closed, total bigint namespace language. -/
namespace ECMA.UMD

structure Signature where
  name : Ident
  arity : Nat
  deriving DecidableEq, Repr

structure Surface where
  alias : Ident
  signatures : List Signature
  deriving DecidableEq, Repr

def Surface.names (s : Surface) := s.signatures.map Signature.name

structure Factory where
  table : Namespaces.Table
  keys : List Ident
  deriving DecidableEq, Repr

structure Program where
  alias : Ident
  factory : Factory
  deriving DecidableEq, Repr

structure Typed where
  surface : Surface
  program : Program
  deriving DecidableEq, Repr

-- A function declaration in the factory is not an export by itself.
-- Only a shorthand property in the final returned object exposes it.
def Factory.entry (f : Factory) (name : Ident) : Option Namespaces.Entry :=
  if name ∈ f.keys then Namespaces.lookup f.table [] name else none

def Factory.get (f : Factory) (name : Ident) : Option Namespaces.Function :=
  (f.entry name).bind Namespaces.Entry.fn

theorem Factory.hidden (f : Factory) (name : Ident) (absent : name ∉ f.keys) :
    f.get name = none := by simp [get, entry, absent]

def Factory.matchesSignature (f : Factory) (s : Signature) : Bool :=
  (f.get s.name).any fun fn => fn.result.isNone && fn.params.length == s.arity

def Factory.Implements (f : Factory) (s : Signature) : Prop :=
  ∃ fn, f.get s.name = some fn ∧ fn.result = none ∧ fn.params.length = s.arity

theorem Factory.matches_iff (f : Factory) (s : Signature) :
    f.matchesSignature s = true ↔ f.Implements s := by
  simp [matchesSignature, Implements, Option.any_eq_true]

def Surface.check (s : Surface) (p : Program) : Bool :=
  s.alias == p.alias && decide s.names.Nodup && decide p.factory.keys.Nodup &&
    s.names.all p.factory.keys.contains && p.factory.keys.all s.names.contains &&
    s.signatures.all p.factory.matchesSignature

-- TypeScript signatures describe a set of names. The order of their
-- declarations is independent of the actual object insertion order.
structure Implements (s : Surface) (p : Program) : Prop where
  sameAlias : s.alias = p.alias
  distinct : s.names.Nodup
  unique : p.factory.keys.Nodup
  keys : ∀ name, name ∈ s.names ↔ name ∈ p.factory.keys
  methods : ∀ sig ∈ s.signatures, p.factory.Implements sig

theorem Surface.check_iff (s : Surface) (p : Program) :
    s.check p = true ↔ Implements s p := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem, Factory.matches_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨same, distinct⟩, unique⟩, declared⟩, exposed⟩, methods⟩
    exact ⟨same, distinct, unique, fun name => ⟨declared name, exposed name⟩, methods⟩
  · intro h
    exact ⟨⟨⟨⟨⟨h.sameAlias, h.distinct⟩, h.unique⟩, fun name => (h.keys name).mp⟩,
      fun name => (h.keys name).mpr⟩, h.methods⟩

theorem Implements.private_name {s : Surface} {p : Program} (ok : Implements s p)
    {name : Ident} (absent : name ∉ s.names) : p.factory.get name = none :=
  p.factory.hidden name (fun h => absent ((ok.keys name).mpr h))

theorem Implements.has_method {s : Surface} {p : Program} (ok : Implements s p)
    {name : Ident} (exposed : name ∈ p.factory.keys) :
    ∃ sig ∈ s.signatures, sig.name = name ∧ p.factory.Implements sig := by
  obtain ⟨sig, mem, eq⟩ := List.mem_map.mp ((ok.keys name).mpr exposed)
  exact ⟨sig, mem, eq, ok.methods sig mem⟩

inductive ModuleBinding where
  | absent | null | object | other
  deriving DecidableEq, Repr

inductive DefineBinding where
  | absent | other | callable (amd : Bool)
  deriving DecidableEq, Repr

inductive Route where
  | commonJS | amd | global
  deriving DecidableEq, Repr

structure Library where
  serial : Nat
  factory : Factory
  deriving DecidableEq, Repr

structure Host where
  moduleBinding : ModuleBinding := .absent
  defineBinding : DefineBinding := .absent
  next : Nat := 0
  exports : Option Library := none
  globals : Ident → Option Library := fun _ => none
  registry : List Factory := []

inductive Event where
  | construct (serial : Nat)
  | writeExports (serial : Nat)
  | register
  | writeGlobal (name : Ident) (serial : Nat)
  deriving DecidableEq, Repr

structure Loading where
  route : Route
  host : Host
  events : List Event

def ModuleBinding.typeObject : ModuleBinding → Bool
  | .null | .object => true
  | _ => false

def DefineBinding.function : DefineBinding → Bool
  | .callable _ => true
  | _ => false

def DefineBinding.marked : DefineBinding → Bool
  | .callable flag => flag
  | _ => false

def Host.route (h : Host) : Route :=
  if h.moduleBinding.typeObject && h.moduleBinding != .null then .commonJS
  else if h.defineBinding.function && h.defineBinding.marked then .amd
  else .global

theorem Host.route_iff (h : Host) :
    (h.route = .commonJS ↔ h.moduleBinding = .object) ∧
    (h.route = .amd ↔ h.moduleBinding ≠ .object ∧ h.defineBinding = .callable true) ∧
    (h.route = .global ↔ h.moduleBinding ≠ .object ∧ h.defineBinding ≠ .callable true) := by
  unfold route
  cases h.moduleBinding <;> cases h.defineBinding <;>
    first | decide | rename_i b; cases b <;> decide

def Program.load (p : Program) (h : Host) : Loading :=
  match h.route with
  | .commonJS =>
    ⟨.commonJS, {h with next := h.next + 1, exports := some ⟨h.next, p.factory⟩},
      [.construct h.next, .writeExports h.next]⟩
  | .amd => ⟨.amd, {h with registry := p.factory :: h.registry}, [.register]⟩
  | .global =>
    let globals := fun key => if key = p.alias then some ⟨h.next, p.factory⟩ else h.globals key
    ⟨.global, {h with next := h.next + 1, globals},
      [.construct h.next, .writeGlobal p.alias h.next]⟩

-- Registrations are stored most recent first. Forcing this registration
-- is a separate operation of the AMD host. No factory ran at define().
def Host.instantiate (h : Host) : Option (Library × Host × List Event) := do
  let factory :: rest := h.registry | none
  return (⟨h.next, factory⟩, {h with next := h.next + 1, registry := rest}, [.construct h.next])

def Loading.receive (name : Ident) (out : Loading) : Option Library :=
  match out.route with
  | .commonJS => out.host.exports
  | .amd => out.host.instantiate.map Prod.fst
  | .global => out.host.globals name

theorem Program.common (p : Program) (h : Host) (active : h.moduleBinding = .object) :
    p.load h = ⟨.commonJS, {h with next := h.next + 1, exports := some ⟨h.next, p.factory⟩},
      [.construct h.next, .writeExports h.next]⟩ := by
  rw [load, h.route_iff.1.mpr active]

theorem Program.defer (p : Program) (h : Host) (noModule : h.moduleBinding ≠ .object)
    (marked : h.defineBinding = .callable true) :
    p.load h = ⟨.amd, {h with registry := p.factory :: h.registry}, [.register]⟩ ∧
    (p.load h).host.instantiate =
      some (⟨h.next, p.factory⟩, {h with next := h.next + 1}, [.construct h.next]) := by
  rw [load, h.route_iff.2.1.mpr ⟨noModule, marked⟩]
  exact ⟨rfl, rfl⟩

theorem Program.global_write (p : Program) (h : Host) (noModule : h.moduleBinding ≠ .object)
    (unmarked : h.defineBinding ≠ .callable true) :
    (p.load h).host.globals p.alias = some ⟨h.next, p.factory⟩ ∧
    (p.load h).events = [.construct h.next, .writeGlobal p.alias h.next] := by
  simp [load, h.route_iff.2.2.mpr ⟨noModule, unmarked⟩]

theorem Program.frame (p : Program) (h : Host) :
    (∀ name, name ≠ p.alias → (p.load h).host.globals name = h.globals name) ∧
    (h.route ≠ .commonJS → (p.load h).host.exports = h.exports) ∧
    (h.route ≠ .amd → (p.load h).host.registry = h.registry) ∧
    (h.route ≠ .global → (p.load h).host.globals = h.globals) := by
  unfold load
  cases h.route <;> simp
  exact fun _ ne eq => absurd eq ne

theorem Program.receive (p : Program) (h : Host) :
    (p.load h).receive p.alias = some ⟨h.next, p.factory⟩ := by
  unfold load
  cases h.route <;> simp [Loading.receive, Host.instantiate]

theorem Implements.available {s : Surface} {p : Program} (ok : Implements s p) (h : Host) :
    (p.load h).receive s.alias = some ⟨h.next, p.factory⟩ := by
  rw [ok.sameAlias, p.receive]

-- The interface observes the actual function selected by the returned
-- object's property and the lexical table captured by that closure.
def Factory.Call (f : Factory) (key : Ident) (args : List Int) (value : Int) : Prop :=
  ∃ e body, f.entry key = some e ∧ e.fn = some body ∧ body.result = none ∧
    args.length = body.params.length ∧ Namespaces.Returns f.table e.scope body args value

def Factory.Correct (f : Factory) :=
  ∀ e ∈ f.table, e.implementation = true → Namespaces.Satisfies f.table e

theorem Factory.entry_checked {f : Factory} {key : Ident} {e : Namespaces.Entry}
    (found : f.entry key = some e) :
    key ∈ f.keys ∧ e ∈ f.table ∧ e.name = key ∧ e.scope = [] := by
  unfold entry at found
  split at found
  · rename_i inside
    obtain ⟨mem, same⟩ := Namespaces.lookup_here found
    simp only [Namespaces.Entry.key, List.cons.injEq] at same
    exact ⟨inside, mem, same⟩
  · contradiction

theorem Factory.Call.unique {f : Factory} {key : Ident} {args : List Int} {v w : Int}
    (left : f.Call key args v) (right : f.Call key args w) : v = w := by
  obtain ⟨e,b,first,body,_,_,ran⟩ := left
  obtain ⟨d,c,second,other,_,_,again⟩ := right
  obtain rfl := Option.some.inj (first.symm.trans second)
  obtain rfl := Option.some.inj (body.symm.trans other)
  exact ran.unique again

theorem Factory.call_private {f : Factory} {key : Ident}
    (privateName : key ∉ f.keys) (args : List Int) (result : Int) :
    ¬ f.Call key args result := by
  rintro ⟨_,_,found,_⟩
  exact privateName (entry_checked found).1

def Factory.Obeys (f : Factory) (sig : Signature) (args : List Int) :=
  ∃ e body post v, f.entry sig.name = some e ∧ Namespaces.Contract f.table e body post ∧
    body.params.length = sig.arity ∧ f.Call sig.name args v ∧
    Namespaces.Returns f.table e.scope post args v

theorem Factory.call_correct {f : Factory} {sig : Signature}
    (typed : f.Implements sig) (verified : f.Correct)
    (args : List Int) (length : args.length = sig.arity) : f.Obeys sig args := by
  obtain ⟨body, get, result, arity⟩ := typed
  obtain ⟨e, found, fn⟩ := Option.bind_eq_some_iff.mp get
  have impl : e.implementation = true := by simp [Namespaces.Entry.implementation, fn, result]
  obtain ⟨func, post, contract, valid⟩ := verified e (entry_checked found).2.1 impl
  obtain rfl := Option.some.inj (fn.symm.trans contract.1)
  have supplied := length.trans arity.symm
  obtain ⟨value, actual, expected⟩ := valid args supplied
  exact ⟨e, body, post, value, found, contract, arity,
    ⟨e, body, found, fn, result, supplied, actual⟩, expected⟩

def Available (s : Surface) (p : Program) : Prop :=
  ∀ h : Host, ∃ lib, (p.load h).receive s.alias = some lib ∧ lib.factory = p.factory ∧
    (∀ sig ∈ s.signatures, ∀ args : List Int, args.length = sig.arity → lib.factory.Obeys sig args) ∧
    ∀ name ∉ s.names, ∀ args result, ¬lib.factory.Call name args result

theorem Implements.available_correct {s : Surface} {p : Program}
    (ok : Implements s p) (verified : p.factory.Correct) : Available s p := by
  intro h
  refine ⟨⟨h.next,p.factory⟩, ok.available h, rfl, ?_, ?_⟩
  · intro sig declared
    exact Factory.call_correct (ok.methods sig declared) verified
  · intro name hidden
    exact Factory.call_private (fun h => hidden ((ok.keys name).mpr h))

end ECMA.UMD
