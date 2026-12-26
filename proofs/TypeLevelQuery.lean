import TypeLevelIndex

/- The operand of an `as const` assertion must be a closed literal.
   In particular it never reads an uninitialized binding or calls user
   code. Tuple elements are scalar and every slot is required. -/
namespace Source.TypeLevel.Query

inductive Literal where
  | text (s : Text)
  | num (n : Int)
  | big (n : Int)
  | flag (b : Bool)
  | null
  deriving DecidableEq, Repr

def Literal.atom : Literal → Atom
  | .text s => .str s
  | .num n => .num n
  | .big n => .big n
  | .flag b => .flag b
  | .null => .null

inductive Value where
  | scalar (x : Literal)
  | tuple (xs : List Literal)
  deriving DecidableEq, Repr

def slots (xs : List Literal) : List Slot := xs.map fun x => [x.atom]

def Value.typeOf : Value → Ty
  | .scalar x => [.scalar x.atom]
  | .tuple xs => [.tuple true (slots xs)]

theorem scalar_exact (x : Literal) (a : Atom) :
    Admits (Value.scalar x).typeOf (.scalar a) ↔ a = x.atom := by
  cases x <;> cases a <;> simp [Admits, Value.typeOf, Literal.atom, Part.fits, Atom.fits, Atom.parent]

theorem tuple_at {xs : List Literal} {i : Nat} {x : Literal} (pos : xs[i]? = some x) :
    SequenceIndex.read (.tuple true (slots xs)) (.scalar (.num i)) = some [x.atom] := by
  rw [SequenceIndex.tuple_at]
  simp [slots, pos]

theorem tuple_number (xs : List Literal) :
    SequenceIndex.read (.tuple true (slots xs)) (.scalar .number) = some (xs.map Literal.atom) := by
  rw [SequenceIndex.tuple_number]
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (fun rest => some (x.atom :: rest)) (Option.some.inj ih)

theorem tuple_length (xs : List Literal) :
    SequenceIndex.read (.tuple true (slots xs)) (.scalar (.str SequenceIndex.lengthKey)) =
      some [.num xs.length] := by
  rw [SequenceIndex.tuple_length]
  simp [slots]

theorem readonly_tuple (xs : List Literal) (target : List Slot) :
    ¬ Subtype (Value.tuple xs).typeOf [.tuple false target] := by
  intro sub
  have h := sub (.tuple true (slots xs))
    ⟨_, List.mem_singleton_self _, Part.fits_refl _⟩
  simp [Admits, Part.fits, compatible] at h

-- Use the same exact decimal bounds for type literals and expressions.
def numeric (negative : Bool) (w : Name) : Option Literal := do
  let big := w.getLast? == some 110
  let digits := if big then w.dropLast else w
  _root_.guard (!digits.isEmpty && digits.all decimalDigit &&
    (digits.length == 1 || digits.head? != some 48))
  let n : Nat := digits.foldl (fun acc digit => acc * 10 + (digit - 48)) 0
  _root_.guard (big || n ≤ 9007199254740991)
  let val := if negative then -(n : Int) else (n : Int)
  return if big then .big val else .num val

private def scalar : List Item → Option Literal
  | [.quoted raw] => Literal.text <$> decode raw
  | [.punct 45, .word w] => numeric true w
  | [.word w] =>
    if w == letters "true" then some (.flag true)
    else if w == letters "false" then some (.flag false)
    else if w == letters "null" then some .null
    else numeric false w
  | _ => none

def initializer : List Item → Option Value
  | [.group 91 []] => some (.tuple [])
  | [.group 91 fields] => do
    let pieces := fields.splitOnP (Item.atCode 44)
    let parts := if pieces.getLast?.any List.isEmpty then pieces.dropLast else pieces
    return .tuple (← parts.mapM scalar)
  | raw => do
    let x ← scalar raw
    _root_.guard (x != .null)
    return .scalar x

private def body (items : List Item) :=
  if items.head?.any (Item.named "export") then items.tail else items

def starts (items : List Item) : Bool :=
  (body items).head?.any (Item.named "const")

def declaration (valid : Name → Bool) (items : List Item) : Option (Name × Value) := do
  let .word kw :: .word name :: .punct 61 :: rhs := body items | none
  let .word k :: .word op :: value := rhs.reverse | none
  _root_.guard (kw == letters "const" && valid name && op == letters "as" && k == letters "const")
  return (name, ← initializer value.reverse)

abbrev Context := List (Name × Value)

def extend (valid : Name → Bool) (ctx : Context) (items : List Item) : Option Context := do
  let entry ← declaration valid items
  _root_.guard (!(ctx.map Prod.fst).contains entry.1)
  return entry :: ctx

def hide (names : List Name) (ctx : Context) :=
  ctx.filter fun entry => !names.contains entry.1

def resolve (ctx : Context) (key : Name) : Option Code :=
  (ctx.find? (fun item => item.1 == key)).map fun item => Code.constant item.2.typeOf

theorem extend_iff {valid : Name → Bool} {ctx later : Context} {items : List Item} :
    extend valid ctx items = some later ↔
    ∃ entry, declaration valid items = some entry ∧ entry.1 ∉ ctx.map Prod.fst ∧
      later = entry :: ctx := by
  simp [extend, Option.bind_eq_some_iff, _root_.guard, failure]
  grind

theorem extend_nodup {valid : Name → Bool} {ctx later : Context} {items : List Item}
    (distinct : (ctx.map Prod.fst).Nodup) (ok : extend valid ctx items = some later) :
    (later.map Prod.fst).Nodup := by
  obtain ⟨entry, _, fresh, rfl⟩ := extend_iff.mp ok
  exact List.nodup_cons.mpr ⟨fresh, distinct⟩

theorem hidden {ctx : Context} {keys : List Name} {key : Name} (member : key ∈ keys) :
    resolve (hide keys ctx) key = none := by
  simp only [resolve, Option.map_eq_none_iff, List.find?_eq_none]
  intro entry present
  have absent := (List.mem_filter.mp present).2
  simp only [beq_iff_eq]
  rintro rfl
  simp [member] at absent

theorem resolves {ctx : Context} {key : Name} {code : Code} (ok : resolve ctx key = some code) :
    ∃ value, (key,value) ∈ ctx ∧ ∀ env, code.eval env = some value.typeOf := by
  obtain ⟨⟨name, value⟩, found, rfl⟩ := Option.map_eq_some_iff.mp ok
  have test := List.find?_some found
  change (name == key) = true at test
  obtain rfl := beq_iff_eq.mp test
  exact ⟨value, List.mem_of_find?_eq_some found, fun _ => rfl⟩

theorem inserted {valid : Name → Bool} {ctx later : Context} {items : List Item}
    (ok : extend valid ctx items = some later) :
    ∃ name value, declaration valid items = some (name,value) ∧
      ∀ env, (resolve later name).bind (fun code => code.eval env) = some value.typeOf := by
  obtain ⟨⟨name,value⟩, parsed, _, rfl⟩ := extend_iff.mp ok
  exact ⟨name,value,parsed,fun _ => by simp [resolve,Code.constant]⟩

end Source.TypeLevel.Query
