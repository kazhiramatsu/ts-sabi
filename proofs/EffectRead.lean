import EffectSyntax

/- Decode each strict module from its own text. A TypeScript function's
   types must be explicit. A JavaScript function cannot obtain a missing
   statement, parameter, or binding from a TypeScript signature. -/
namespace ECMA.Effect
open Source

namespace Reader

def binding (name : Ident) : Bool :=
  !name.isEmpty && !numberHead name && name.all wordUnit &&
    !["arguments", "eval", "undefined", "this", "true", "false", "null", "await",
      "break", "case", "catch", "class", "const", "continue", "debugger", "default",
      "delete", "do", "else", "enum", "export", "extends", "finally", "for", "function",
      "if", "implements", "import", "in", "instanceof", "interface", "let", "new",
      "package", "private", "protected", "public", "return", "static", "super",
      "switch", "throw", "try", "typeof", "var", "void", "while", "with", "yield"
    ].any (fun k => name == letters k)

private def operator : Scalar.Binary → Bool
  | .looseEq | .looseNe | .coalesce | .power | .shl | .shr | .ushr => false
  | _ => true

private def expression : Scalar.Expr → Option Expr
  | .var x => some (.var x)
  | .bool b => some (.lit (.bool b))
  | .big n => some (.lit (.big n))
  | .grouped e => expression e
  | .neg e => (expression e).map (.una .neg)
  | .bitNot e => (expression e).map (.una .bitNot)
  | .not e => (expression e).map (.una .not)
  | .binary op l r => do
    _root_.guard (operator op)
    some (.bin op (← expression l) (← expression r))
  | .branch c y n => do some (.cond (← expression c) (← expression y) (← expression n))
  | _ => none

private def readValue (fuel : Nat) (ts : List Item) : Option (Expr × List Item) := do
  let (value, rest) ← Scalar.parse fuel 1 ts
  some (← expression value, rest)

private def initializer (typed localConst : Bool) : List Item → Option (List Item)
  | .punct 61 :: ts => some ts
  | .punct 58 :: .word ty :: .punct 61 :: ts => do
    _root_.guard (typed && (ty == letters "bigint" || localConst && ty == letters "boolean"))
    some ts
  | _ => none

-- Check the first character before dropping digit separators. In
-- particular, _1n is an identifier and cannot initialize a cell here.
private def literal (raw : List Nat) : Option Nat := do
  _root_.guard (raw.head?.any decimalDigit)
  bigint raw

private def globals (typed : Bool) : Nat → List Item → Option (List (Ident × Int) × List Item)
  | 0, _ => none
  | fuel + 1, .word k :: .word x :: rest => do
    if k != letters "let" then return ([], .word k :: .word x :: rest)
    let ts ← initializer typed false rest
    let (n, tail) ← match ts with
      | .word raw :: .punct 59 :: tail => do some (Int.ofNat (← literal raw), tail)
      | .punct 45 :: .word raw :: .punct 59 :: tail => do some (-Int.ofNat (← literal raw), tail)
      | _ => none
    let (more, remaining) ← globals typed fuel tail
    some ((x, n) :: more, remaining)
  | _, ts => some ([], ts)

private def returned (fuel : Nat) (ts : List Item) : Option (Stmt × List Item) := do
  let (value, rest) ← readValue fuel ts
  match rest with
  | [] => some (.ret value, [])
  | .punct 59 :: tail => some (.ret value, tail)
  | _ => none

private def arm (fuel : Nat) (block : List Item → Option Stmt) :
    List Item → Option (Stmt × List Item)
  | .group 123 body :: ts => do some (← block body, ts)
  | .word k :: ts => do
    _root_.guard (k == letters "return")
    returned fuel ts
  | _ => none

private def arithmetic : Nat → Option Scalar.Binary
  | 43 => some .add
  | 45 => some .sub
  | 42 => some .mul
  | 47 => some .div
  | 37 => some .rem
  | _ => none

-- A compound assignment evaluates the old value before the right
-- operand. Each assignment has a single global identifier as its target.
private def assignment (fuel : Nat) (x : Ident) (ts : List Item) :
    Option (Expr × List Item) := do
  let (value, rest) ← match ts with
    | .punct 61 :: tail => readValue fuel tail
    | .punct code :: .punct 61 :: tail => do
      let op ← arithmetic code
      let (rhs, rest) ← readValue fuel tail
      some (.bin op (.var x) rhs, rest)
    | _ => none
  let .punct 59 :: tail := rest | none
  some (value, tail)

-- Source.group keeps the declarations of a nested block inside a single
-- item. Only declarations directly in the enclosing block matter here.
private def laterLocals : List Item → List Ident
  | [] => []
  | t :: ts =>
    let rest := laterLocals ts
    match ts with
    | .word x :: _ => if t.named "const" then x :: rest else rest
    | _ => rest

-- A then arm ending in a return may be followed by an else arm or the
-- rest of the function. A const later in the enclosing block is already
-- in scope, but uninitialized, when entering the then arm. Its name is
-- reserved there, even though its value is unavailable.
private def block (typed : Bool) (reserved : List Ident) : Nat → List Item → Option Stmt
  | 0, _ | _, [] => none
  | fuel + 1, .word k :: items => do
    if k == letters "return" then
      let (value, []) ← returned fuel items | none
      return value
    if k == letters "const" then
      let .word x :: rest := items | none
      _root_.guard (!reserved.contains x)
      let init ← initializer typed true rest
      let (value, .punct 59 :: tail) ← readValue fuel init | none
      return .bind x value (← block typed reserved fuel tail)
    if k == letters "if" then
      let .group 40 test :: rest := items | none
      let (condition, []) ← readValue fuel test | none
      let (yes, rest) ← arm fuel (block typed (laterLocals rest ++ reserved) fuel) rest
      let no ← match rest with
        | .word kw :: tail =>
          if kw == letters "else" then
            match tail with
            | [.group 123 body] => block typed reserved fuel body
            | .word starter :: _ => do
              _root_.guard (starter != letters "const")
              block typed reserved fuel tail
            | _ => none
          else block typed reserved fuel rest
        | _ => none
      return .branch condition yes no
    let (value, tail) ← assignment fuel k items
    some (.write k value (← block typed reserved fuel tail))
  | _, _ => none

private def parameters (typed : Bool) (ts : List Item) : Option (List Ident) := do
  if ts.isEmpty then return []
  let parts := ts.splitOnP (Item.atCode 44)
  let parts := if parts.getLast?.any List.isEmpty then parts.dropLast else parts
  parts.mapM fun arg => match arg with
    | [.word x] => do _root_.guard (!typed); some x
    | [.word x, .punct 58, .word ty] => do _root_.guard (typed && ty == letters "bigint"); some x
    | _ => none

private def declarations (typed : Bool) (limit : Nat) :
    Nat → List Item → Option (List Decl)
  | _, [] => some []
  | _, [.word kw, .group 123 [], .punct 59] => do
    _root_.guard (!typed && kw == letters "export")
    some []
  | 0, _ => none
  | fuel + 1, t :: ts => do
    let exported := t.named "export"
    let .word kw :: .word name :: .group 40 args :: rest := if exported then ts else t :: ts | none
    _root_.guard (kw == letters "function")
    let params ← parameters typed args
    let rest ← if typed then do
        let .punct 58 :: .word ty :: tail := rest | none
        _root_.guard (ty == letters (if specName name then "boolean" else "bigint"))
        some tail
      else some rest
    let .group 123 body :: tail := rest | none
    let stmt ← block typed [] limit body
    some (⟨exported, name, params, stmt⟩ :: (← declarations typed limit fuel tail))

def raw (typed : Bool) (text : List Nat) : Option Script := do
  let items ← group [] [] (← lex text)
  let (cells, rest) ← globals typed (items.length + 1) items
  let decls ← declarations typed text.length rest.length rest
  some ⟨cells, decls⟩

-- Only already-initialized scalar bindings are available to the next
-- statement. All expression forms with references, calls or mutation
-- outside this fragment are rejected.
def allowed (names : List Ident) : Expr → Bool
  | .lit (.bool _) | .lit (.big _) => true
  | .var x => names.contains x
  | .una .not e | .una .neg e | .una .bitNot e => allowed names e
  | .bin op x y => operator op && allowed names x && allowed names y
  | .cond c y n => allowed names c && allowed names y && allowed names n
  | _ => false

def valid (allNames cells : List Ident) : List Ident → Stmt → Bool
  | locals, .ret e => allowed (locals ++ cells) e
  | locals, .write x rhs next =>
    cells.contains x && allowed (locals ++ cells) rhs && valid allNames cells locals next
  | locals, .bind x init next =>
    binding x && !allNames.contains x && !locals.contains x && allowed (locals ++ cells) init &&
      valid allNames cells (x :: locals) next
  | locals, .branch c y n =>
    allowed (locals ++ cells) c && valid allNames cells locals y && valid allNames cells locals n

end Reader

def allNames (s : Script) := s.names ++ s.decls.map Decl.name

def WellScoped (s : Script) : Prop :=
  s.decls ≠ [] ∧ (allNames s).Nodup ∧ (allNames s).all Reader.binding ∧
    ∀ d ∈ s.decls, (d.params ++ allNames s).Nodup ∧ d.params.all Reader.binding ∧
      Reader.valid (allNames s) (if specName d.name then [] else s.names) d.params d.body

instance (s : Script) : Decidable (WellScoped s) := by unfold WellScoped; infer_instance

private def read (typed : Bool) (text : List Nat) : Option Script := do
  let s ← Reader.raw typed text
  if WellScoped s then some s else none

def readTS (text : List Nat) : Option Script := read true text
def readJS (text : List Nat) : Option Script := read false text

variable {s : Script} {text : List Nat} {d : Decl}

private theorem checked {typed : Bool} (h : read typed text = some s) : WellScoped s := by
  unfold read at h
  obtain ⟨script, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h
    assumption
  · contradiction

theorem readTS_scoped (h : readTS text = some s) : WellScoped s := checked (typed := true) h
theorem readJS_scoped (h : readJS text = some s) : WellScoped s := checked (typed := false) h

theorem WellScoped.distinct (h : WellScoped s) : (allNames s).Nodup := h.2.1

theorem WellScoped.params (h : WellScoped s) (hd : d ∈ s.decls) :
    (d.params ++ allNames s).Nodup := (h.2.2.2 d hd).1

theorem Reader.valid_writes {names cells locals : List Ident} {body : Stmt}
    (h : valid names cells locals body) : ∀ x ∈ body.writes, x ∈ cells := by
  induction body generalizing locals with
  | ret => simp [Stmt.writes]
  | write x rhs next ih =>
    simp only [valid, Bool.and_eq_true, List.contains_iff_mem] at h
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · exact h.1.1
    · exact ih h.2 n hn
  | bind x init next ih =>
    simp only [valid, Bool.and_eq_true] at h
    exact ih h.2
  | branch c yes no ihy ihn =>
    simp only [valid, Bool.and_eq_true] at h
    intro n hn
    rcases List.mem_append.mp hn with hy | hn
    · exact ihy h.1.2 n hy
    · exact ihn h.2 n hn

theorem WellScoped.writes (h : WellScoped s) (hd : d ∈ s.decls) (x : Ident)
    (written : x ∈ d.body.writes) : x ∈ s.names := by
  have mem := Reader.valid_writes (h.2.2.2 d hd).2.2 x written
  split at mem
  · contradiction
  · exact mem

theorem WellScoped.spec (h : WellScoped s) (hd : d ∈ s.decls) (spec : specName d.name) :
    Reader.valid (allNames s) [] d.params d.body := by
  simpa only [spec, ↓reduceIte] using (h.2.2.2 d hd).2.2

theorem WellScoped.pure (h : WellScoped s) (hd : d ∈ s.decls) (spec : specName d.name) :
    d.body.writes = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  exact List.not_mem_nil (Reader.valid_writes (h.spec hd spec) x hx)

-- Free reads count all branches, including dead ones. A local const
-- removes its name from the continuation, never from its own initializer.
mutual
  def Reader.reads : Expr → List Ident
    | .lit _ => []
    | .var x => [x]
    | .una _ e => Reader.reads e
    | .bin _ l r => Reader.reads l ++ Reader.reads r
    | .cond c y n => Reader.reads c ++ Reader.reads y ++ Reader.reads n
    | .bind x init e => Reader.reads init ++ (Reader.reads e).filter (· != x)
    | .call x args => x :: Reader.argReads args
    | .prim _ args => Reader.argReads args

  def Reader.argReads : List Expr → List Ident
    | [] => []
    | e :: es => Reader.reads e ++ Reader.argReads es
end

def Stmt.reads : Stmt → List Ident
  | .ret e => Reader.reads e
  | .write _ e next => Reader.reads e ++ next.reads
  | .bind x e next => Reader.reads e ++ next.reads.filter (· != x)
  | .branch c y n => Reader.reads c ++ y.reads ++ n.reads

theorem Reader.allowed_reads {names : List Ident} {e : Expr}
    (h : allowed names e) (x : Ident) (hx : x ∈ Reader.reads e) : x ∈ names := by
  cases e with
  | lit => simp [Reader.reads] at hx
  | var y =>
    have eq : x = y := List.mem_singleton.mp hx
    subst x
    exact List.contains_iff_mem.mp h
  | una op e =>
    cases op <;> simp only [allowed] at h <;>
      first | contradiction | exact Reader.allowed_reads h x hx
  | bin op l r =>
    simp only [allowed, Bool.and_eq_true] at h
    rcases List.mem_append.mp hx with hl | hr
    · exact Reader.allowed_reads h.1.2 x hl
    · exact Reader.allowed_reads h.2 x hr
  | cond c y n =>
    simp only [allowed, Bool.and_eq_true] at h
    rcases List.mem_append.mp hx with hcy | hn
    · rcases List.mem_append.mp hcy with hc | hy
      · exact Reader.allowed_reads h.1.1 x hc
      · exact Reader.allowed_reads h.1.2 x hy
    · exact Reader.allowed_reads h.2 x hn
  | bind | call | prim => contradiction
termination_by structural e

theorem Reader.valid_reads {names cells locals : List Ident} {body : Stmt}
    (h : valid names cells locals body) (x : Ident) (hx : x ∈ body.reads) :
    x ∈ locals ++ cells := by
  induction body generalizing locals with
  | ret => exact Reader.allowed_reads h x hx
  | write y rhs next ih =>
    simp only [valid, Bool.and_eq_true] at h
    rcases List.mem_append.mp hx with he | hn
    · exact Reader.allowed_reads h.1.2 x he
    · exact ih h.2 hn
  | bind y e next ih =>
    simp only [valid, Bool.and_eq_true] at h
    rcases List.mem_append.mp hx with he | hn
    · exact Reader.allowed_reads h.1.2 x he
    · obtain ⟨hn, ne⟩ := List.mem_filter.mp hn
      have mem := ih h.2 hn
      exact (List.mem_cons.mp mem).resolve_left (bne_iff_ne.mp ne)
  | branch c yes no ihy ihn =>
    simp only [valid, Bool.and_eq_true] at h
    rcases List.mem_append.mp hx with hcy | hn
    · rcases List.mem_append.mp hcy with hc | hy
      · exact Reader.allowed_reads h.1.1 x hc
      · exact ihy h.1.2 hy
    · exact ihn h.2 hn

theorem WellScoped.spec_reads (h : WellScoped s) (hd : d ∈ s.decls) (spec : specName d.name)
    (x : Ident) (hx : x ∈ d.body.reads) : x ∈ d.params := by
  simpa only [List.append_nil] using Reader.valid_reads (h.spec hd spec) x hx

theorem WellScoped.reads (h : WellScoped s) (hd : d ∈ s.decls) (x : Ident)
    (hx : x ∈ d.body.reads) : x ∈ d.params ++ s.names := by
  have mem := Reader.valid_reads (h.2.2.2 d hd).2.2 x hx
  split at mem
  · exact List.mem_append_left _ (by simpa only [List.append_nil] using mem)
  · exact mem

end ECMA.Effect
