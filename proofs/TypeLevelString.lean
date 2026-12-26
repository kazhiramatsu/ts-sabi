import TypeLevelSemantics

/- Intrinsic string mapping types in an unaugmented TypeScript library.
   Each accepted input has a finite union of literal strings. We only
   implement fixed, context-independent mappings. An unknown conversion
   must not be treated as an identity or dropped from a union. -/
namespace Source.TypeLevel.LiteralCase

inductive Kind where
  | upper | lower | capitalize | uncapitalize
  deriving DecidableEq, Repr

def Kind.first : Kind → Bool
  | .capitalize | .uncapitalize => true
  | _ => false

def Kind.toUpper : Kind → Bool
  | .upper | .capitalize => true
  | _ => false

-- A UTF-16 code unit can expand into multiple units. Keep this table
-- closed under its own outputs, including the combining dot and Greek mu.
def convert (upper : Bool) (u : UInt16) : Option Text :=
  let n := u.toNat
  let inRange := fun a b : Nat => a ≤ n && n ≤ b
  if upper && (inRange 97 122 || inRange 0xe0 0xf6 || inRange 0xf8 0xfe) then
    some [UInt16.ofNat (n - 32)]
  else if !upper && (inRange 65 90 || inRange 0xc0 0xd6 || inRange 0xd8 0xde) then
    some [UInt16.ofNat (n + 32)]
  else if upper && n == 0xdf then some [83,83]
  else if upper && n == 0xff then some [0x178]
  else if !upper && n == 0x178 then some [0xff]
  else if upper && n == 0x131 then some [73]
  else if !upper && n == 0x130 then some [105,0x307]
  else if upper && (n == 0xb5 || n == 0x3bc) then some [0x39c]
  else if !upper && n == 0x39c then some [0x3bc]
  else if n < 256 || inRange 0x130 0x131 || n == 0x178 || n == 0x307 ||
      n == 0x39c || n == 0x3bc || inRange 0x3040 0x30ff || inRange 0x4e00 0x9fff ||
      inRange 0xd800 0xdfff then some [u]
  else none

-- A leading surrogate may not be considered in isolation when it begins
-- a non-BMP letter. The compilers can even disagree about capitalization
-- at this boundary. Accept lone units and the uncased Emoticons block.
def compatible (u : UInt16) (rest : Text) : Bool :=
  match rest with
  | [] => true
  | v :: _ =>
    !(0xd800 ≤ u && u ≤ 0xdbff && 0xdc00 ≤ v && v ≤ 0xdfff) ||
      (u == 0xd83d && 0xde00 ≤ v && v ≤ 0xde4f)

def text (k : Kind) : Text → Option Text
  | [] => some []
  | u :: rest => do
    _root_.guard (compatible u rest)
    let a ← convert k.toUpper u
    if k.first then return a ++ rest
    return a ++ (← text k rest)

-- This relation describes the position of each changed fragment and
-- the exact remaining suffix. The proof quantifies over arbitrary strings.
def Maps (k : Kind) : Text → Text → Prop
  | [],result => result = []
  | u :: rest,result =>
    compatible u rest = true ∧ ∃ a, convert k.toUpper u = some a ∧
      ∃ tail, (if k.first then tail = rest else Maps k rest tail) ∧ result = a ++ tail

theorem text_iff {k : Kind} {s t : Text} : text k s = some t ↔ Maps k s t := by
  induction s generalizing t with
  | nil => simp [text,Maps,eq_comm]
  | cons u rest ih =>
    cases ok : compatible u rest <;> cases first : k.first <;>
      simp [text,Maps,ok,first,_root_.guard,failure,bind,Option.bind_eq_some_iff,ih] <;>
      simp only [eq_comm]

theorem deterministic {k : Kind} {s t t' : Text} (a : Maps k s t) (b : Maps k s t') :
    t = t' :=
  Option.some.inj ((text_iff.mpr a).symm.trans (text_iff.mpr b))

theorem capitalize_suffix {k : Kind} (first : k.first = true) {u : UInt16} {xs t : Text}
    (ok : text k (u :: xs) = some t) :
    ∃ fragment, convert k.toUpper u = some fragment ∧ t = fragment ++ xs := by
  obtain ⟨_,fragment,hit,tail,used,eq⟩ := text_iff.mp ok
  have h : tail = xs := by simpa [first] using used
  exact ⟨fragment,hit,h ▸ eq⟩

theorem incompatible {u : UInt16} {xs : Text} (k : Kind) (bad : compatible u xs = false) :
    text k (u :: xs) = none := by simp [text,bad,_root_.guard]

theorem deseret (k : Kind) (tail : Text) : text k (0xd801 :: 0xdc28 :: tail) = none :=
  incompatible k rfl

theorem upper_sharp_s (rest : Text) :
    text .capitalize (0xdf :: rest) = some (83 :: 83 :: rest) := by
  cases rest <;> rfl

theorem lower_dotted_i (rest : Text) :
    text .uncapitalize (0x130 :: rest) = some (105 :: 0x307 :: rest) := by
  cases rest <;> rfl

def apply (k : Kind) (src : Ty) : Option Ty := do
  let input ← src.mapM asKey
  return strings (← input.mapM (text k))

theorem exact_image {k : Kind} {src out : Ty} (ok : apply k src = some out) (t : Text) :
    Admits out (.scalar (.str t)) ↔ ∃ s, .scalar (.str s) ∈ src ∧ Maps k s t := by
  obtain ⟨input,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨output,done,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  rw [strings_iff,mapM_values done]
  simp only [key_origin read,text_iff]

theorem all_inputs {k : Kind} {src out : Ty} (ok : apply k src = some out)
    {p : Part} (mem : p ∈ src) : ∃ s t, p = .scalar (.str s) ∧ Maps k s t ∧
        Admits out (.scalar (.str t)) := by
  have image := exact_image ok
  obtain ⟨input,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨output,done,_⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨s,inside,found⟩ := mapM_inputs read mem
  have eq : p = .scalar (.str s) := by
    cases p with
    | scalar a => cases a <;> cases found; rfl
    | array | tuple | record => contradiction
  obtain ⟨t,_,hit⟩ := mapM_inputs done inside
  exact ⟨s,t,eq,text_iff.mp hit,(image t).mpr ⟨s,eq ▸ mem,text_iff.mp hit⟩⟩

theorem never (k : Kind) : apply k [] = some [] := rfl

theorem broad (k : Kind) : apply k [.scalar .string] = none := rfl

theorem empty_literal (k : Kind) : apply k [.scalar (.str [])] = some [.scalar (.str [])] := rfl

end Source.TypeLevel.LiteralCase
