import JsxBodyRead

/- Pairs a private JSX factory in the TSX and emitted JS with one
   exported renderer and its affine contract. Intrinsics have lower-case
   ASCII names with optional namespaces. Upper-case names and static
   members of UI resolve to private components. Text and quoted attributes
   use the JSX decoder. Braced strings and JS literals use ordinary escapes.
   Spreads are restricted to fresh object literals or dense literal arrays.
   A nested JSX attribute is the sole prop. Only a whole empty child
   expression may consist of a comment. -/
namespace ECMA.JSX
open Source

namespace Reader

private inductive Input where
  | argument (name : Ident)
  | property (parameter : Ident)

private def term (x : Input) (fuel : Nat) (es : List Item) : Option Formula := do
  match x with
  | .argument name => Objects.Locals.Reader.term fuel (some name) es
  | .property p =>
    let e ← Objects.Locals.Reader.scalar fuel es
    return exchange (← Objects.Locals.Reader.arithmetic {target := some p} e)

private def lowerName (n : Ident) : Bool :=
  n.head?.any (fun c => 97 ≤ c && c ≤ 122) &&
  n.all (fun c => c < 128 && (wordUnit c || c == 45) && c != 36)

private def intrinsic (tag : Ident) : Bool :=
  match tag.splitOn 58 with
  | [s] => lowerName s
  | [ns, s] => lowerName ns && lowerName s
  | _ => false

private def assigned (x : Input) (fuel : Nat) (flag : Bool) (key : Ident)
    (expr : List Item) : Option (Field Formula) := do
  if flag && key == letters "active" then
    let [.word b] := expr | none
    _root_.guard (b == letters "true" || b == letters "false")
    return .active (b == letters "true")
  _root_.guard (key == letters "value")
  return .value (← term x fuel expr)

private def property (x : Input) (fuel : Nat) (flag : Bool) : List Item → Option (Field Formula)
  | .word key :: .punct 58 :: expr => assigned x fuel flag key expr
  | [.quoted key, .punct 58, .quoted s] => do
    _root_.guard (key == letters "xml:lang")
    return .language (← Source.decode s)
  | _ => none

private def fields (x : Input) (fuel : Nat) (flag : Bool) (raw : List Item) : Option (List (Field Formula)) :=
  if raw.isEmpty then some [] else (raw.splitOnP (Item.atCode 44)).mapM (property x fuel flag)

private def unique (fs : List (Field Formula)) : Bool :=
  let indices := fs.map (fun f => match f with
    | .value _ => 0
    | .language _ => 1
    | .active _ => 2)
  indices.eraseDups.length == fs.length

private def attrs (flag : Bool) (x : Input) (fuel : Nat) : List Item → Option Attributes
  | [] => some []
  | .word name :: .punct 61 :: .group 123 expr :: rest => do
    return .direct (← assigned x fuel flag name expr) :: (← attrs flag x fuel rest)
  | .word ns :: .punct 58 :: .word key :: .punct 61 :: .quoted s :: rest => do
    _root_.guard (ns == letters "xml" && key == letters "lang" && !s.contains 92)
    return .direct (.language (← Text.literal s)) :: (← attrs flag x fuel rest)
  | .word ns :: .punct 58 :: .word key :: .punct 61 :: .group 123 [.quoted s] :: rest => do
    _root_.guard (ns == letters "xml" && key == letters "lang")
    return .direct (.language (← Source.decode s)) :: (← attrs flag x fuel rest)
  | .group 123 [.punct 46, .punct 46, .punct 46, .group 123 members] :: rest => do
    let fs ← fields x fuel flag members
    _root_.guard (unique fs)
    return .spread fs :: (← attrs flag x fuel rest)
  | .word name :: rest => do
    _root_.guard (flag && name == letters "active")
    return .direct (.active true) :: (← attrs flag x fuel rest)
  | _ => none

private def openTag (ctx : Context) (s : List Nat) : Option (Tag × List Nat) := do
  let (name, after) := s.span fun c => !space c && ![47,60,62,123].contains c
  let typed := after.head? == some 60
  let tail ← if typed then skipPrefix (letters "<bigint>") after else some after
  if intrinsic name then
    _root_.guard (!typed)
    return (⟨ctx.factory,.intrinsic name⟩, tail)
  match name.splitOn 46 with
  | [n] => return (← ctx.component n false typed, tail)
  | [obj, n] =>
    _root_.guard (obj == letters "UI")
    return (← ctx.component n true typed, tail)
  | _ => none

private def attributesOf (ctx : Context) (x : Input) (s : List Nat) : Option Attributes := do
  let as ← attrs ctx.factory.hasFlag x (s.length + 1) (← items s)
  _root_.guard (unique (as.filterMap fun a => match a with
    | .direct p => some p
    | .spread _ => none))
  return as

private def closeTag (t : Tag) (s : List Nat) : Bool :=
  match t.target with
  | .fragment => s.isEmpty
  | .intrinsic name => s == name
  | .component f => s == f.name
  | .member f => s == letters "UI." ++ f.name

private def scalarChild (x : Input) (fuel : Nat) (raw : List Item) : Option (Tree α) := do
  if let [.quoted value] := raw then
    return .text (← Source.decode value)
  return .expr (← term x fuel raw)

private def dense (x : Input) (fuel : Nat) (raw : List Item) : Option (Forest α) := do
  if raw.isEmpty then return .nil
  let values ← (raw.splitOnP (Item.atCode 44)).mapM (scalarChild (α := α) x fuel)
  return values.foldr Forest.cons .nil

-- A quoted '>' in an attribute and a quoted '}' inside a braced
-- expression are part of the literal. Unterminated quotes fail closed.
private def before (stop quote : Nat) (escaped : Bool) (acc : List Nat) :
    List Nat → Option (List Nat × List Nat)
  | [] => none
  | c :: cs =>
    if quote != 0 then
      before stop (if !escaped && c == quote then 0 else quote)
        (!escaped && c == 92) (c :: acc) cs
    else if c == stop then some (acc.reverse, cs)
    else before stop (if c == 34 || c == 39 then c else 0) false (c :: acc) cs

private def openings (n : Nat) : List Nat → Nat × List Nat
  | [] => (n, [])
  | 40 :: rest => openings (n+1) rest
  | c :: rest => if space c then openings n rest else (n, c :: rest)

private def closings : Nat → List Nat → Option (List Nat)
  | 0, raw => do
    let 125 :: tail := raw.dropWhile space | none
    return tail
  | n+1, raw => do
    let 41 :: tail := raw.dropWhile space | none
    closings n tail

private def nestedValue (s : List Nat) : Option (Option Nat × List Nat) := do
  let tail ← skipPrefix (letters "value") (s.dropWhile space)
  let 61 :: init := tail.dropWhile space | none
  match init.dropWhile space with
  | 60 :: rest => return (none, 60 :: rest)
  | 123 :: rest =>
    let (depth, raw) := openings 0 rest
    _root_.guard (raw.head? == some 60)
    return (some depth, raw)
  | _ => none

private def afterBlock : List Nat → Option (List Nat)
  | 42 :: 47 :: tail => some tail
  | _ :: tail => afterBlock tail
  | [] => none

private def comment (s : List Nat) : Option (List Nat) := do
  let after ← match s.dropWhile space with
    | 47 :: 42 :: rest => afterBlock rest
    | 47 :: 47 :: rest => some (rest.dropWhile fun c => !lineEnd c)
    | _ => none
  let 125 :: more := after.dropWhile space | none
  return more

mutual
  private def element (ctx : Context) (x : Input) : Nat → List Nat → Option (Tree Attributes × List Nat)
    | 0, _ => none
    | fuel + 1, 60 :: rest => do
      if let 62 :: tail := rest then
        let fragment : Tag := ⟨ctx.factory,.fragment⟩
        let (cs, more) ← children ctx x fuel fragment tail
        return (.node fragment [] cs, more)
      let (tag, suffix) ← openTag ctx rest
      if let some (depth, expr) := nestedValue suffix then
        let (arg, after) ← element ctx x fuel expr
        let ending ← match depth with
          | none => some after
          | some d => closings d after
        match ending.dropWhile space with
        | 47 :: 62 :: tail => return (.nested tag arg .nil, tail)
        | 62 :: tail =>
          let (cs, more) ← children ctx x fuel tag tail
          return (.nested tag arg cs, more)
        | _ => return ← none
      let (header, tail) ← before 62 0 false [] suffix
      let closed := header.getLast? == some 47
      let as ← attributesOf ctx x (if closed then header.dropLast else header)
      if closed then return (.node tag as .nil, tail)
      let (cs, more) ← children ctx x fuel tag tail
      return (.node tag as cs, more)
    | _, _ => none
  private def children (ctx : Context) (x : Input) : Nat → Tag → List Nat → Option (Forest Attributes × List Nat)
    | 0, _, _ => none
    | _ + 1, t, 60 :: 47 :: rest => do
      let (name, 62 :: tail) := rest.span (· != 62) | none
      _root_.guard (closeTag t name)
      return (.nil, tail)
    | fuel + 1, t, 60 :: rest => do
      let (c, more) ← element ctx x fuel (60 :: rest)
      let (cs, tail) ← children ctx x fuel t more
      return (.cons c cs, tail)
    | fuel + 1, t, 123 :: rest => do
      if let some after := comment rest then
        return ← children ctx x fuel t after
      let (depth, raw) := openings 0 rest
      if raw.head? == some 60 then
        let (c, after) ← element ctx x fuel raw
        let (cs, tail) ← children ctx x fuel t (← closings depth after)
        return (.cons c cs, tail)
      let (s, more) ← before 125 0 false [] rest
      let (cs, tail) ← children ctx x fuel t more
      if s.all space then return (cs,tail)
      let raw ← items s
      if let [.punct 46, .punct 46, .punct 46, .group 91 ds] := raw then
        return (.spread (← dense x s.length ds) cs, tail)
      return (.cons (← scalarChild x s.length raw) cs, tail)
    | fuel + 1, t, c :: rest => do
      let (s, more) := (c :: rest).span fun n => n != 60 && n != 123
      let str ← Text.child s
      let (cs, tail) ← children ctx x fuel t more
      return (if str.isEmpty then cs else .cons (.text str) cs, tail)
    | _, _, _ => none
end

private def returned (body : List Item) : Option (List Item) := do
  let [.word ret :: expr, []] := body.splitOnP (Item.atCode 59) | none
  _root_.guard (ret == letters "return")
  return expr

private def placeholder : Nat → List Item → Bool
  | fuel + 1, [.group 40 inner] => placeholder fuel inner
  | _, [.word hole] => hole == letters "__jsx"
  | _, _ => false

private def render (ctx : Context) (e : Objects.Locals.Reader.Entry)
    (x : Ident) (empty : α) : Tree α → Option (Render α)
  | .node tag p cs =>
    some ⟨e.name, x, ctx.components, ctx.members, tag, p, none, cs, e.post, []⟩
  | .nested tag arg cs =>
    some ⟨e.name, x, ctx.components, ctx.members, tag, empty, some arg, cs, e.post, []⟩
  | _ => none

def sourceBody (ctx : Context) (body : List Nat) : Option File := do
  let (head, rest) := body.span (· != 60)
  -- A semicolon may terminate a character reference inside the JSX.
  -- Consume the element before checking the statement terminator.
  let .word _ :: .word _ :: .word _ :: .punct 40 :: .word binder :: _ ← lex head | none
  let (tree, suffix) ← element ctx (.argument binder) (rest.length + 1) rest
  -- Group the signature and contract independently. Preserve the
  -- newline-sensitive return production in the masked body.
  let (e, x) ← entry ctx true (head ++ letters " __jsx" ++ suffix)
  _root_.guard (x == binder && placeholder head.length (← returned e.code))
  render ctx e x [] tree

private def jsTag (ctx : Context) : List Item → Option Tag
  | [.word name] =>
    if name == letters "Fragment" then some ⟨ctx.factory,.fragment⟩ else ctx.component name false false
  | [.word obj, .punct 46, .word name] => do
    _root_.guard (obj == letters "UI")
    ctx.component name true false
  | [.quoted name] => do
    _root_.guard (intrinsic name)
    return ⟨ctx.factory,.intrinsic name⟩
  | _ => none

private def argument (ctx : Context) (x : Input) (fuel : Nat) : Item → Option Argument
  | .word k => if k == letters "null" then some none else none
  | .group 123 members => do return some (← fields x fuel ctx.factory.hasFlag members)
  | _ => none

private def factoryCall : Nat → List Item → Bool
  | n+1, [.group 40 inner] => factoryCall n inner
  | _, [.word name, .group 40 _] => name == letters "h"
  | _, _ => false

mutual
  private def expression (ctx : Context) (x : Input) : Nat → List Item → Option (Tree Argument)
    | 0, _ => none
    | fuel + 1, [.group 40 inner] => expression ctx x fuel inner
    | fuel + 1, [.word name, .group 40 args] => do
      _root_.guard (name == letters "h")
      let raw :: [props] :: rest := args.splitOnP (Item.atCode 44) | none
      let tag ← jsTag ctx raw
      let kids ← arguments ctx x fuel rest
      if let .group 123 (.word key :: .punct 58 :: val) := props then
        if key == letters "value" && factoryCall fuel val then
          return .nested tag (← expression ctx x fuel val) kids
      return .node tag (← argument ctx x fuel props) kids
    | _ + 1, [.quoted s] => do
      return .text (← Source.decode s)
    | fuel + 1, raw => do return .expr (← term x fuel raw)
  private def arguments (ctx : Context) (x : Input) : Nat → List (List Item) → Option (Forest Argument)
    | 0, _ => none
    | _ + 1, [] => some .nil
    | fuel + 1, [.punct 46, .punct 46, .punct 46, .group 91 ds] :: rest => do
      return .spread (← dense x fuel ds) (← arguments ctx x fuel rest)
    | fuel + 1, a :: rest => do
      return .cons (← expression ctx x fuel a) (← arguments ctx x fuel rest)
end

def emissionBody (ctx : Context) (body : List Nat) : Option Emitted := do
  let (e, x) ← entry ctx false body
  render ctx e x none (← expression ctx (.argument x) body.length (← returned e.code))

private def parens : Nat → List Nat → Option (List Nat)
  | 0, rest => some rest
  | n+1, rest => do
    let 41 :: tail := rest.dropWhile space | none
    parens n tail

private def sourceComponent : ReadBody Attributes := fun ctx p raw => do
  let (depth,expr) := openings 0 raw
  if expr.head? == some 60 then
    let (t,tail) ← element ctx (.property p) (raw.length+1) expr
    return (t, ← parens depth tail)
  let (es,tail) := raw.span (· != 59)
  return (.expr (← term (.property p) raw.length (← items es)),tail)

private def emittedComponent : ReadBody Argument := fun ctx p raw => do
  let (es,tail) ← before 59 0 false [] raw
  let t ← expression ctx (.property p) (es.length+1) (← items es)
  match t with
  | .text _ => none
  | _ => return (t,59 :: tail)

def sourceWith (next : Following β) (text : List Nat) : Option (File × List β) := do
  let block ← withBodies true Tree.lowered sourceComponent next text
  let f ← sourceBody block.context block.exported
  if wellScoped f.components block.layouts then
    some ({f with layouts := block.layouts}, block.checks)
  else none

def emissionWith (next : Following β) (text : List Nat) : Option (Emitted × List β) := do
  let block ← withBodies false id emittedComponent next text
  let g ← emissionBody block.context block.exported
  return ({g with layouts := block.layouts}, block.checks)

theorem source_checked {next : Following β} {text : List Nat} {f : File} {checks : List β}
    (ok : sourceWith next text = some (f, checks)) : wellScoped f.components f.layouts = true := by
  unfold sourceWith at ok
  obtain ⟨block,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨r,_,checked⟩ := Option.bind_eq_some_iff.mp rest
  split at checked
  · cases checked
    assumption
  contradiction

def source (text : List Nat) : Option File := do
  let (f,_) ← sourceWith (fun _ _ tail => some ((),tail)) text
  return f

def emission (text : List Nat) : Option Emitted := do
  let (g,_) ← emissionWith (fun _ _ tail => some ((),tail)) text
  return g

end Reader

def readTS := Reader.source
def readJS := Reader.emission

def Corresponds (ts js : List Nat) (f : File) :=
  readTS ts = some f ∧ readJS js = some f.lowered

def readPair (ts js : List Nat) : Option File := do
  let f ← readTS ts
  let g ← readJS js
  if g = f.lowered then some f else none

def check (ts js : List Nat) := (readPair ts js).any File.verify

def executeTS (ts : List Nat) (x : Int) := (readTS ts).map (·.execute x)
def executeJS (js : List Nat) (x : Int) := (readJS js).map (·.execute x)

def Executed (ts js : List Nat) (o : Observation) :=
  ∃ calls, executeTS ts o.input = some ⟨.big o.result, calls⟩ ∧
           executeJS js o.input = some ⟨.big o.result, calls⟩

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ x, Executed ts js (f.observe x) ∧ f.holds (f.observe x) = true

def Counterexample (ts js : List Nat) (f : File) (o : Observation) : Prop :=
  Executed ts js o ∧ f.holds o = false

variable {ts js : List Nat} {f : File}

theorem readPair_iff : readPair ts js = some f ↔ Corresponds ts js f := by
  constructor
  · intro accepted
    obtain ⟨a, source, rest⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨b, emission, checked⟩ := Option.bind_eq_some_iff.mp rest
    split at checked
    · cases checked
      subst b
      exact ⟨source, emission⟩
    contradiction
  · intro pair
    simp [readPair, pair.1, pair.2]

theorem Corresponds.checked (pair : Corresponds ts js f) : wellScoped f.components f.layouts = true := by
  obtain ⟨⟨_,checks⟩,decoded,found⟩ := Option.bind_eq_some_iff.mp pair.1
  cases found
  exact Reader.source_checked decoded

theorem Corresponds.execution (pair : Corresponds ts js f) (x : Int) :
    executeTS ts x = executeJS js x := by
  simp [executeTS, executeJS, pair.1, pair.2, File.compile]

theorem Corresponds.executed (pair : Corresponds ts js f) (x : Int) :
    Executed ts js (f.observe x) := by
  refine ⟨(f.execute x).calls, ?_⟩
  change executeTS ts x = _ ∧ executeJS js x = _
  rw [← pair.execution, ← f.executed]
  simp [executeTS, pair.1]

theorem Corresponds.correct (pair : Corresponds ts js f) (verified : f.verify = true) :
    ProgramCorrect ts js :=
  ⟨f, pair, fun x => ⟨pair.executed x, f.verify_iff.mp verified x⟩⟩

theorem Corresponds.exposes {o : Observation} (pair : Corresponds ts js f)
    (hit : f.counterexample = some o) : Counterexample ts js f o := by
  obtain ⟨eq, failed⟩ := File.counterexample_correct hit
  refine ⟨?_, failed⟩
  rw [eq]
  exact pair.executed _

theorem Corresponds.refuted {o : Observation} (pair : Corresponds ts js f)
    (hit : f.counterexample = some o) : ¬ProgramCorrect ts js := by
  rintro ⟨g, other, all⟩
  obtain rfl := Option.some.inj (pair.1.symm.trans other.1)
  have yes := (all o.input).2
  obtain ⟨eq, failed⟩ := File.counterexample_correct hit
  rw [← eq, failed] at yes
  contradiction

theorem program_iff : check ts js = true ↔ ProgramCorrect ts js := by
  constructor
  · intro ok
    obtain ⟨file, found, yes⟩ := (Option.any_eq_true ..).mp ok
    exact (readPair_iff.mp found).correct yes
  · rintro ⟨file, pair, all⟩
    have yes := file.verify_iff.mpr fun x => (all x).2
    simp [check, readPair_iff.mpr pair, yes]

end ECMA.JSX
