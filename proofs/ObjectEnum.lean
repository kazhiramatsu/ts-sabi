import ObjectLocalSpec
import ObjectIndex
import ObjectReplay

/- A module-private ordinary enum is initialized once by the emitted
   IIFE. No caller has a reference to the table. The outer assignment
   of a numeric member uses the result of the inner assignment as key.
   String members only have the forward data property. -/
namespace ECMA.Objects.Enums

abbrev Units := List UInt16

structure Integer where
  val : Int
  bound : val.natAbs ≤ 4294967295
  deriving DecidableEq

theorem Integer.safe (i : Integer) : i.val.natAbs ≤ 2^53 := by
  have := i.bound
  omega

def Integer.keyOf (n : Int) : Key :=
  if n < 0 then .str (45 :: Key.digits (n.natAbs+1) n.natAbs [])
  else .index n.toNat

inductive Atom where
  | number (i : Integer)
  | text (s : Units)
  deriving DecidableEq

def Atom.numeric (v : Int) : Option Atom :=
  if h : v.natAbs ≤ 4294967295 then some (.number ⟨v,h⟩) else none

def Atom.key : Atom → Key
  | .number i => Integer.keyOf i.val
  | .text s => .str s

def Atom.value : Atom → Val
  | .number i => .prim (.num (.fromBig i.val))
  | .text s => .prim (.str s)

def Atom.desc (a : Atom) : Descriptor := ⟨.data a.value true, true, true⟩

-- Only exact integer numbers and strings reach property conversion.
def propertyKey : Val → Action Key
  | .prim (.str s) => ret (.str s)
  | .prim (.num n) =>
    match n.toBig? with
    | some i => ret (Integer.keyOf i)
    | none => unsupported
  | _ => unsupported

theorem Atom.property (a : Atom) : propertyKey a.value = ret a.key := by
  cases a with
  | number i => simp only [value, key, propertyKey, JSNumber.toBig_fromBig i.val i.safe]
  | text => rfl

theorem Atom.injective : Function.Injective Atom.value := by
  intro a b eq
  cases a with
  | text => cases b <;> simp [value] at eq ⊢; exact eq
  | number i =>
    cases b with
    | text => simp [value] at eq
    | number j =>
      have same : JSNumber.fromBig i.val = JSNumber.fromBig j.val := by
        simpa [value] using eq
      have h := congrArg JSNumber.toBig? same
      simp only [JSNumber.toBig_fromBig i.val i.safe, JSNumber.toBig_fromBig j.val j.safe,
        Option.some.injEq] at h
      cases i
      cases j
      simp_all

structure Member where
  name : Units
  initial : Atom
  deriving DecidableEq

abbrev Table := List (Key × Atom)

def store (key : Key) (a : Atom) : Table → Table
  | [] => [(key,a)]
  | (k,v) :: tail =>
    if key = k then (key,a) :: tail else (k,v) :: store key a tail

def record (entries : Table) : Obj :=
  {proto := some 0, props := entries.map (fun kv => (kv.1, kv.2.desc))}

def holder : Ref := 1

def heap (s : Heap) (entries : Table) := put (put s 0 {}) holder (record entries)

variable {k : Key} {a : Atom} {entries : Table} {s : Heap}

theorem descriptor (entries : Table) (k : Key) :
    (record entries).own k = (entries.lookup k).map Atom.desc := by
  induction entries with
  | nil => rfl
  | cons pair tail ih =>
    obtain ⟨j,b⟩ := pair
    simp only [record, Obj.own] at ih ⊢
    by_cases same : k = j
    · subst j; simp
    · simp [List.lookup, Bool.beq_eq_decide_eq, same, ih]

theorem define_record (entries : Table) (key : Key) (a : Atom) :
    (record entries).define key a.desc = record (store key a entries) := by
  have props : update key a.desc (record entries).props = (record (store key a entries)).props := by
    induction entries with
    | nil => rfl
    | cons pair tail ih =>
      obtain ⟨j,b⟩ := pair
      by_cases h : key = j
      · subst j; simp [record, update, store]
      · simpa [record, update, store, h] using ih
  simp [Obj.define, props]
  rfl

theorem stored (entries : Table) (key : Key) (v : Atom) :
    (store key v entries).lookup key = some v := by
  induction entries with
  | nil => simp [store]
  | cons pair rest ih =>
    obtain ⟨j,b⟩ := pair
    by_cases h : key = j
    · subst j; simp [store]
    · simp [store, List.lookup, Bool.beq_eq_decide_eq, h, ih]

theorem stored_other {key j : Key} (ne : j ≠ key) (v : Atom) (entries : Table) :
    (store key v entries).lookup j = entries.lookup j := by
  induction entries with
  | nil => simp [store, List.lookup, Bool.beq_eq_decide_eq, ne]
  | cons pair rest ih =>
    obtain ⟨k,a⟩ := pair
    by_cases h : key = k
    · subst k; simp [store, List.lookup, Bool.beq_eq_decide_eq, ne]
    · simp [store, List.lookup, h, ih]

theorem heap_at (s : Heap) (entries : Table) :
    heap s entries holder = record entries := put_here ..

theorem heap_parent (s : Heap) (entries : Table) : heap s entries 0 = {} := by
  simp [heap, holder]

theorem heap_frame (s : Heap) (entries : Table) {r : Ref} (free : 1 < r) :
    heap s entries r = s r := by
  simp [heap, holder, put, Nat.ne_of_gt free, Nat.ne_of_gt (Nat.lt_trans (by decide : 0 < 1) free)]

theorem heap_update (s : Heap) (entries : Table) (k : Key) (a : Atom) :
    put (heap s entries) holder ((heap s entries holder).define k a.desc) =
      heap s (store k a entries) := by
  rw [heap_at, define_record]
  funext r
  by_cases same : r = holder <;> simp [heap, put, same]

def get (k : Key) := ordinaryGet Locals.noHooks 2 holder k (.ref holder)

theorem get_at (hit : entries.lookup k = some a) (s : Heap) :
    get k (heap s entries) = some ⟨heap s entries, .ok a.value, []⟩ := by
  have own : (heap s entries holder).own k = some a.desc := by
    rw [heap_at, descriptor, hit]; rfl
  unfold get
  rw [(Resolves.own own).get 1]
  rfl

def assign (k : Key) (v : Val) : Action Val := do
  requireSet (ordinarySet Locals.noHooks 2 holder k v (.ref holder))
  ret v

theorem assign_at (s : Heap) (entries : Table) (k : Key) (a : Atom) :
    assign k a.value (heap s entries) =
      some ⟨heap s (store k a entries), .ok a.value, [.define holder k a.value]⟩ := by
  have own : (heap s entries holder).own k = (entries.lookup k).map Atom.desc := by
    rw [heap_at, descriptor]
  have descriptor : dataDescriptor (heap s entries holder) k a.value = some a.desc := by
    rw [dataDescriptor, own]
    cases entries.lookup k with
    | none => rw [heap_at]; rfl
    | some v => rfl
  have write : writeData (.ref holder) k a.value (heap s entries) =
      some ⟨heap s (store k a entries), .ok true, [.define holder k a.value]⟩ := by
    simp [writeData, descriptor]
    simp [Bind.bind, bindAction, commit, ret, heap_update]
  have set : ordinarySet Locals.noHooks 2 holder k a.value (.ref holder) (heap s entries) =
      some ⟨heap s (store k a entries), .ok true, [.define holder k a.value]⟩ := by
    cases found : entries.lookup k with
    | none =>
      rw [found] at own
      have missing : Resolves (heap s entries) k holder 2 none := by
        apply Resolves.parent (y := 0) own
        · rw [heap_at]; rfl
        · apply Resolves.missing <;> rw [heap_parent] <;> rfl
      rw [missing.set 0]
      exact write
    | some v =>
      rw [found] at own
      have found : Resolves (heap s entries) k holder 1 (some v.desc) := Resolves.own own
      rw [found.set 1]
      exact write
  exact bind_ok (ys := []) (bind_ok (ys := []) set rfl) rfl

def Member.install (entries : Table) (m : Member) : Table :=
  let next := store (.str m.name) m.initial entries
  match m.initial with
  | .text _ => next
  | .number i => store (Integer.keyOf i.val) (.text m.name) next

def Member.events (m : Member) : List Event :=
  let first := Event.define holder (.str m.name) m.initial.value
  match m.initial with
  | .text _ => [first]
  | .number i => [first, .define holder (Integer.keyOf i.val) (.prim (.str m.name))]

def Member.exec (m : Member) : Action Unit := do
  let assigned ← assign (.str m.name) m.initial.value
  match m.initial with
  | .text _ => ret ()
  | .number _ =>
    let reverse ← propertyKey assigned
    let _ ← assign reverse (.prim (.str m.name))
    ret ()

theorem Member.exact (m : Member) (s : Heap) (entries : Table) :
    m.exec (heap s entries) = some ⟨heap s (m.install entries), .ok (), m.events⟩ := by
  obtain ⟨name, initial⟩ := m
  cases initial with
  | text text => exact bind_ok (ys := []) (assign_at s entries _ (.text text)) rfl
  | number i =>
    let k := Integer.keyOf i.val
    let next := store (.str name) (.number i) entries
    apply bind_ok (ys := [.define holder k (.prim (.str name))])
      (assign_at s entries _ (.number i))
    rw [Atom.property]
    exact bind_ok (ys := [.define holder k (.prim (.str name))]) (xs := []) (v := k)
      (t := heap s next) rfl (bind_ok (ys := []) (assign_at s next k (.text name)) rfl)

theorem number_reverse (name : Units) (i : Integer) (entries : Table) :
    (Member.install entries ⟨name, .number i⟩).lookup (Integer.keyOf i.val) = some (.text name) :=
  stored ..

theorem number_forward (name : Units) (i : Integer) (entries : Table)
    (distinct : Key.str name ≠ Integer.keyOf i.val) :
    (Member.install entries ⟨name, .number i⟩).lookup (.str name) = some (.number i) :=
  (stored_other distinct _ _).trans (stored ..)

theorem string_forward (name value : Units) (entries : Table) :
    (Member.install entries ⟨name, .text value⟩).lookup (.str name) = some (.text value) :=
  stored ..

theorem string_no_reverse (name value : Units) (entries : Table) (different : value ≠ name) :
    (Member.install entries ⟨name, .text value⟩).lookup (.str value) =
      entries.lookup (.str value) :=
  stored_other (by simpa using different) _ _

def Member.away (key : Key) (m : Member) : Prop :=
  key ≠ .str m.name ∧ match m.initial with
    | .text _ => True
    | .number i => key ≠ Integer.keyOf i.val

theorem Member.untouched (m : Member) (entries : Table) (free : m.away k) :
    (m.install entries).lookup k = entries.lookup k := by
  obtain ⟨name, initial⟩ := m
  cases initial with
  | text => exact stored_other free.1 _ _
  | number => exact (stored_other free.2 _ _).trans (stored_other free.1 _ _)

def populate (entries : Table) : List Member → Table
  | [] => entries
  | m :: tail => populate (m.install entries) tail

def installAll : List Member → Action Unit
  | [] => ret ()
  | m :: tail => do
    m.exec
    installAll tail

theorem installAll_exact (s : Heap) (entries : Table) (members : List Member) :
    installAll members (heap s entries) =
      some ⟨heap s (populate entries members), .ok (), members.flatMap Member.events⟩ := by
  induction members generalizing entries with
  | nil => rfl
  | cons m tail ih => exact bind_ok (m.exact s entries) (ih (m.install entries))

-- Replay is independent of the table summarizer. A recorded
-- assignment uses the shared ordinary [[Set]] and descriptor rules.
theorem assign_logged (k : Key) (v : Val) : Replay.Recorded (assign k v) := by
  have hooks : Replay.RecordedHooks Locals.noHooks := fun _ _ _ => Replay.missing
  apply (Replay.require_logged (Replay.set_logged hooks _ _ _ _ _)).bind
  exact fun _ => Replay.returned _

theorem property_logged (v : Val) : Replay.Recorded (propertyKey v) := by
  unfold propertyKey
  split
  · exact Replay.returned _
  · split
    · exact Replay.returned _
    · exact Replay.missing
  · exact Replay.missing

theorem Member.logged (m : Member) : Replay.Recorded m.exec := by
  unfold exec
  apply (assign_logged _ _).bind
  intro v
  split
  · exact Replay.returned _
  · apply (property_logged v).bind
    intro k
    apply (assign_logged k _).bind
    exact fun _ => Replay.returned _

theorem installAll_logged (members : List Member) : Replay.Recorded (installAll members) := by
  induction members with
  | nil => exact Replay.returned _
  | cons m rest ih => exact m.logged.bind (fun _ => ih)

theorem populate_append (before after : List Member) (entries : Table) :
    populate entries (before ++ after) = populate (populate entries before) after := by
  induction before generalizing entries with
  | nil => rfl
  | cons m tail ih => exact ih (m.install entries)

theorem populate_untouched {members : List Member}
    (free : ∀ m ∈ members, m.away k) (entries : Table) :
    (populate entries members).lookup k = entries.lookup k := by
  induction members generalizing entries with
  | nil => rfl
  | cons m tail ih =>
    rw [populate, ih (fun b h => free b (List.mem_cons_of_mem _ h))]
    exact m.untouched entries (free _ List.mem_cons_self)

theorem last_reverse (before after : List Member) (name : Units) (i : Integer)
    (free : ∀ m ∈ after, m.away (Integer.keyOf i.val)) (s : Heap) :
    let members := before ++ ⟨name, .number i⟩ :: after
    get (Integer.keyOf i.val) (heap s (populate [] members)) =
      some ⟨heap s (populate [] members), .ok (.prim (.str name)), []⟩ := by
  apply get_at (a := .text name)
  rw [populate_append, populate, populate_untouched free]
  exact number_reverse ..

-- A selector is either a constant key or a key obtained by reading
-- another member of the initialized enum, as in Flags[Flags.Both].
inductive Selector where
  | literal (value : Atom)
  | member (name : Units)
  deriving DecidableEq

def Selector.resolve (table : Table) : Selector → Option Atom
  | .literal v => some v
  | .member name => table.lookup (.str name)

def Selector.eval : Selector → Action Val
  | .literal v => ret v.value
  | .member name => get (.str name)

def Selector.key (sel : Selector) : Action Key := sel.eval >>= propertyKey

theorem Selector.exact {sel : Selector} (ok : sel.resolve entries = some a) (s : Heap) :
    sel.key (heap s entries) = some ⟨heap s entries, .ok a.key, []⟩ := by
  have got : sel.eval (heap s entries) = some ⟨heap s entries, .ok a.value, []⟩ := by
    cases sel with
    | literal => cases ok; rfl
    | member => exact get_at ok s
  exact bind_ok (ys := []) got (by rw [Atom.property]; rfl)

def strictMatch : Val → Val → Bool
  | .prim v, .prim w => ECMA.strict v w
  | _, _ => false

-- Evaluating the decision procedure never has to run the binary64
-- rounding algorithm. On this fragment strict equality agrees with
-- exact integer / UTF-16 equality, even across distinct atom kinds.
theorem strict_exact (a b : Atom) : strictMatch a.value b.value = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq]
  cases a with
  | text u => cases b <;> simp [strictMatch, Atom.value, ECMA.strict]
  | number i =>
    cases b with
    | text => simp [strictMatch, Atom.value, ECMA.strict]
    | number j =>
      simp only [strictMatch, Atom.value, ECMA.strict, JSNumber.eq, JSNumber.fromBig,
        JSNumber.raw_ord, JSNum.eq_ord, beq_iff_eq]
      constructor
      · intro same
        apply Atom.injective
        simp [Atom.value, JSNumber.fromBig, same]
      · intro same
        cases same
        rfl

def hasOwn (k : Key) : Action Bool := do
  let s ← current
  ret ((s holder).own k).isSome

theorem hasOwn_at (entries : Table) (k : Key) (s : Heap) :
    hasOwn k (heap s entries) = some ⟨heap s entries, .ok (entries.lookup k).isSome, []⟩ := by
  simp [hasOwn, heap_at, descriptor, ret]

structure Test where
  selector : Selector
  expected : Option Atom
  positive : Bool
  deriving DecidableEq

def Test.test (table : Table) (t : Test) : Option Bool := do
  let a ← t.selector.resolve table
  match t.expected with
  | none => return (table.lookup a.key).isSome == t.positive
  | some b =>
    let v ← table.lookup a.key
    return (v == b) == t.positive

def Test.eval (t : Test) : Action Bool := do
  let k ← t.selector.key
  match t.expected with
  | none => return (← hasOwn k) == t.positive
  | some b =>
    let v ← get k
    ret (strictMatch v b.value == t.positive)

variable {t : Test} {answer : Bool}

theorem Test.exact (ok : t.test entries = some answer) (s : Heap) :
    t.eval (heap s entries) = some ⟨heap s entries, .ok answer, []⟩ := by
  obtain ⟨a, found, rest⟩ := Option.bind_eq_some_iff.mp ok
  apply bind_ok (ys := []) (Selector.exact found s)
  cases h : t.expected with
  | none =>
    rw [h] at rest
    cases rest
    exact bind_ok (ys := []) (hasOwn_at entries a.key s) rfl
  | some b =>
    rw [h] at rest
    obtain ⟨v, hit, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact bind_ok (ys := []) (get_at hit s) (by rw [strict_exact]; rfl)

def testAll (table : Table) : List Test → Option Bool
  | [] => some true
  | test :: tail => do
    if ← test.test table then testAll table tail else some false

def evalAll : List Test → Action Bool
  | [] => ret true
  | test :: tail => do
    if ← test.eval then evalAll tail else ret false

theorem testAll_exact {tests : List Test} (ok : testAll entries tests = some answer) (s : Heap) :
    evalAll tests (heap s entries) = some ⟨heap s entries, .ok answer, []⟩ := by
  induction tests with
  | nil => cases ok; rfl
  | cons test tail ih =>
    obtain ⟨keep, first, rest⟩ := Option.bind_eq_some_iff.mp ok
    apply bind_ok (ys := []) (Test.exact first s)
    cases keep with
    | true => exact ih rest
    | false => cases rest; rfl

-- Conversion follows the existing ECMA intrinsic, including its
-- non-integral Number error. Certified enum values are exact integers.
def convert : Val → Action Int
  | .prim v =>
    match Intrinsic.convertBig v with
    | some (.ok (.big k)) => ret k
    | some (.error e) => abrupt (.error e)
    | _ => unsupported
  | _ => unsupported

theorem convert_integer (i : Integer) : convert (Atom.number i).value = ret i.val := by
  simp only [Atom.value, convert, Intrinsic.convertBig, JSNumber.integer_fromBig i.val i.safe,
    JSNumber.asInt_fromBig i.val i.safe, ↓reduceIte]

inductive Output where
  | input
  | lit (n : Int)
  | member (name : Units)
  | add (l r : Output)
  | sub (l r : Output)
  | scale (k : Int) (e : Output)
  deriving DecidableEq

def Output.resolve (table : Table) : Output → Option Locals.Expr
  | .input => some .input
  | .lit n => some (.lit n)
  | .member name => do
    let some (.number i) := table.lookup (.str name) | none
    return .lit i.val
  | .add l r => do return .add (← l.resolve table) (← r.resolve table)
  | .sub l r => do return .sub (← l.resolve table) (← r.resolve table)
  | .scale k e => do return .scale k (← e.resolve table)

def Output.eval (x : Int) : Output → Action Int
  | .input => ret x
  | .lit n => ret n
  | .member name => get (.str name) >>= convert
  | .add l r => do return (← l.eval x) + (← r.eval x)
  | .sub l r => do return (← l.eval x) - (← r.eval x)
  | .scale k e => do return k * (← e.eval x)

theorem Output.exact {o : Output} {e : Locals.Expr} (ok : o.resolve entries = some e)
    (s : Heap) (x : Int) :
    o.eval x (heap s entries) = some ⟨heap s entries, .ok (e.eval x 0), []⟩ := by
  induction o generalizing e with
  | input | lit => cases ok; rfl
  | member name =>
    simp only [resolve] at ok
    split at ok
    · rename_i i found
      cases ok
      exact bind_ok (ys := []) (get_at found s) (by rw [convert_integer]; rfl)
    · contradiction
  | add l r ihl ihr | sub l r ihl ihr =>
    obtain ⟨a, left, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b, right, eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    exact bind_ok (ys := []) (ihl left) (bind_ok (ys := []) (ihr right) rfl)
  | scale k expr ih =>
    obtain ⟨a, found, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact bind_ok (ys := []) (ih found) rfl

structure Program where
  members : List Member
  tests : List Test
  yes : Output
  no : Output
  deriving DecidableEq

def Program.table (p : Program) := populate [] p.members
def Program.events (p : Program) := p.members.flatMap Member.events
def Program.summary (p : Program) : Option Locals.Expr := do
  let answer ← testAll p.table p.tests
  (if answer then p.yes else p.no).resolve p.table

-- The local var starts undefined. In the canonical IIFE argument
-- E || (E = {}), the right branch creates and binds the fresh object.
-- Holder and its prototype occupy the module's two reserved locations.
def Program.load (p : Program) : Action Unit := fun s => installAll p.members (heap s [])

def Program.invoke (p : Program) (x : Int) : Action Int := do
  if ← evalAll p.tests then p.yes.eval x else p.no.eval x

def Program.calls (p : Program) : List Int → Action (List Int)
  | [] => ret []
  | x :: rest => do
    let v ← p.invoke x
    let tail ← p.calls rest
    ret (v :: tail)

theorem Program.loaded (p : Program) (s : Heap) :
    p.load s = some ⟨heap s p.table, .ok (), p.events⟩ := installAll_exact s [] p.members

theorem Program.replayed (p : Program) (s : Heap) :
    Replay.replay (heap s []) p.events = some (heap s p.table) :=
  installAll_logged p.members _ _ (p.loaded s)

theorem Program.invoke_at {p : Program} {e : Locals.Expr} (ok : p.summary = some e)
    (s : Heap) (x : Int) :
    p.invoke x (heap s p.table) = some ⟨heap s p.table, .ok (e.eval x 0), []⟩ := by
  obtain ⟨answer, checked, selected⟩ := Option.bind_eq_some_iff.mp ok
  apply bind_ok (ys := []) (testAll_exact checked s)
  cases answer with
  | true => exact Output.exact selected s x
  | false => exact Output.exact selected s x

theorem Program.calls_at {p : Program} {e : Locals.Expr} (ok : p.summary = some e)
    (s : Heap) (inputs : List Int) :
    p.calls inputs (heap s p.table) =
      some ⟨heap s p.table, .ok (inputs.map fun x => e.eval x 0), []⟩ := by
  induction inputs with
  | nil => rfl
  | cons x rest ih =>
    exact bind_ok (ys := []) (Program.invoke_at ok s x) (bind_ok (ys := []) ih rfl)

abbrev Observation := Locals.Observation

structure File where
  enumName : Ident
  name : Ident
  input : Ident
  program : Program
  clauses : List Locals.Clause
  deriving DecidableEq

def File.supported (f : File) := f.program.summary.isSome

def File.decision (f : File) : Locals.File :=
  let expr := f.program.summary.getD (.lit 0)
  ⟨f.name, some f.input, .ordinary (.literal none expr), f.clauses⟩

def File.observe (f : File) (x : Int) := f.decision.observe x
def File.holds (f : File) (o : Observation) := f.clauses.all (Locals.Clause.eval o)
def File.verify (f : File) := f.supported && f.decision.verify
def File.counterexample (f : File) := if f.supported then f.decision.counterexample else none

theorem File.verify_iff (f : File) :
    f.verify = true ↔ f.supported = true ∧ ∀ x, f.holds (f.observe x) = true := by
  rw [verify, Bool.and_eq_true, f.decision.verify_iff]
  rfl

theorem File.counterexample_correct {f : File} {o : Observation}
    (hit : f.counterexample = some o) : o = f.observe o.input ∧ f.holds o = false := by
  unfold counterexample at hit
  split at hit
  · exact Locals.File.counterexample_correct hit
  · contradiction

def File.run (f : File) (inputs : List Int) : Action (List Int) := do
  f.program.load
  f.program.calls inputs

theorem File.executed {f : File} (ok : f.supported = true) (s : Heap) (inputs : List Int) :
    f.run inputs s =
      some ⟨heap s f.program.table, .ok (inputs.map fun x => (f.observe x).result), f.program.events⟩ := by
  obtain ⟨expr, found⟩ := Option.isSome_iff_exists.mp ok
  have run := bind_ok (next := fun _ => f.program.calls inputs)
    (f.program.loaded s) (Program.calls_at found s inputs)
  simp only [List.append_nil] at run
  simp only [observe, decision, found, Option.getD_some]
  exact run

end ECMA.Objects.Enums
