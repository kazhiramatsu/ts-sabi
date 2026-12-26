import RawTemplate

/- ECMA-262 §§12.9.6 and 13.2.8.6. Lower an untagged template to
   ordinary *tokens*, with one String.prototype.concat call per
   substitution. A failing conversion must prevent evaluation of the
   next expression. Template contents never become executable source.
   The standard lexer handles all files without code backticks. -/
namespace Source.Template

private inductive Mode where
  | code
  | quote (delimiter : Nat) (escaped : Bool)
  | line
  | block (star : Bool)

-- §12.7.3. Preserve escaped ordinary identifiers, but never turn an
-- escaped spelling into a keyword, literal, or numeric token. Property
-- IdentifierNames may contain reserved words. Complete Unicode ID_Start
-- and ID_Continue validation still belongs to the compiler's JS parser.
private def starting : Nat → List String
  | 97 => ["await"]
  | 98 => ["break"]
  | 99 => ["case", "catch", "class", "const", "continue"]
  | 100 => ["debugger", "default", "delete", "do"]
  | 101 => ["else", "enum", "export", "extends"]
  | 102 => ["false", "finally", "for", "function"]
  | 105 => ["if", "implements", "import", "in", "instanceof", "interface"]
  | 108 => ["let"]
  | 110 => ["new", "null"]
  | 112 => ["package", "private", "protected", "public"]
  | 114 => ["return"]
  | 115 => ["static", "super", "switch"]
  | 116 => ["this", "throw", "true", "try", "typeof"]
  | 118 => ["var", "void"]
  | 119 => ["while", "with"]
  | 121 => ["yield"]
  | _ => []

def reserved (name : List Nat) : Bool :=
  (starting (name.headD 0)).any fun word => name == letters word

-- The direct strict readers exclude shadowing the distinguished
-- undefined value as well as strict-mode reserved bindings.
def strictBinding (name : List Nat) : Bool :=
  !name.isEmpty && !numberHead name && name.all wordUnit && !reserved name &&
    name != letters "arguments" && name != letters "eval" && name != letters "undefined"

private def identifierUnit (n : Nat) : Bool :=
  wordUnit n && !space n && n ≤ 0x10ffff && (n < 0xd800 || 0xe000 ≤ n)

private def escapedWord (braced : Bool) (acc : List Nat) :
    List Nat → Option (List Nat × List Nat)
  | [] => if braced then none else some (acc.reverse, [])
  | 92 :: 117 :: 123 :: ns =>
    if braced then none else escapedWord true (123 :: 117 :: 92 :: acc) ns
  | n :: ns =>
    if braced then
      if n == 125 then escapedWord false (n :: acc) ns
      else if (hexDigit n).isSome then escapedWord true (n :: acc) ns else none
    else if n == 92 || (wordUnit n && !space n) then escapedWord false (n :: acc) ns
    else some (acc.reverse, n :: ns)

private def identifier (acc raw : List Nat) : Option Unit := do
  let (first, before) := acc.span (fun n => wordUnit n && !space n)
  let [.word name] ← Source.scan .code [] [] (first.reverse ++ raw) | none
  _root_.guard (!numberHead name && name.all identifierUnit &&
    !name.head?.any (fun c => c == 0x200c || c == 0x200d))
  if reserved name then
    let tokens ← Source.scan .code [] [] before.reverse
    _root_.guard (tokens.getLast? == some (.punct 46))

-- Stop only at a code backtick, or at the end of a substitution.
-- Nested templates, braces in substitution code and regular expression
-- literals are outside the fragment. Quotes and comments remain opaque.
private def chunk (sub : Bool) (mode : Mode) (gap : Nat) (acc : List Nat) :
    Nat → List Nat → Option (List Token × Option (List Nat))
  | _, [] => do
    _root_.guard (!sub)
    return (← Source.scan .code [] [] acc.reverse, none)
  | 0, _ => none
  | fuel + 1, n :: ns => do
    match mode with
    | .quote q escaped =>
      let next := if !escaped && n == q then Mode.code else .quote q (!escaped && n == 92)
      chunk sub next gap (n :: acc) fuel ns
    | .line => chunk sub (if lineEnd n then .code else .line) gap (n :: acc) fuel ns
    | .block star =>
      let next := if star && n == 47 then Mode.code else .block (n == 42)
      chunk sub next gap (n :: acc) fuel ns
    | .code =>
      -- These two characters are whitespace only for the TS lexer.
      _root_.guard (n != 0x85 && n != 0x200b)
      -- Disallow joining separate punctuators across trivia. A decimal
      -- fraction can still follow the question mark of a conditional.
      _root_.guard (!(gap == 63 && n == 63) && !((gap == 60 || gap == 62) && n == 61))
      _root_.guard (!(gap == 63 && n == 46) || ns.head?.any decimalDigit)
      let separated := if gap != 0 then gap else acc.headD 0
      if space n then return ← chunk sub .code separated (n :: acc) fuel ns
      if n == 96 || (sub && n == 125) then
        _root_.guard (!sub || n == 125)
        return (← Source.scan .code [] [] acc.reverse, some ns)
      _root_.guard (!sub || n != 123)
      if n == 92 then
        let (word, rest) ← escapedWord false [] (n :: ns)
        identifier acc word
        return ← chunk sub .code 0 (word.reverse ++ acc) fuel rest
      if n == 34 || n == 39 then return ← chunk sub (.quote n false) 0 (n :: acc) fuel ns
      if n == 47 then
        match ns with
        | 47 :: rest => return ← chunk sub .line separated (47 :: n :: acc) fuel rest
        | 42 :: rest => return ← chunk sub (.block false) separated (42 :: n :: acc) fuel rest
        | _ => pure ()
      chunk sub .code 0 (n :: acc) fuel ns

-- CRLF and CR normalize to LF in a cooked template. Keep every escape
-- for the UTF-16 decoder, including line continuations. Deleting a
-- continuation early could join disjoint hex digits into one escape
-- or turn a valid NUL and a later decimal digit into an octal escape.
private def segment (acc : List Nat) : List Nat → Option (Token × Bool × List Nat)
  | [] | [92] => none
  | 96 :: rest => do
    _root_.guard (decode acc.reverse).isSome
    return (.quoted acc.reverse, false, rest)
  | 36 :: 123 :: rest => do
    _root_.guard (decode acc.reverse).isSome
    return (.quoted acc.reverse, true, rest)
  | 92 :: 13 :: 10 :: rest => segment (10 :: 13 :: 92 :: acc) rest
  | 92 :: n :: rest => segment (n :: 92 :: acc) rest
  | 13 :: 10 :: rest | 13 :: rest | 10 :: rest => segment (110 :: 92 :: acc) rest
  | n :: rest => segment (n :: acc) rest

private def substitutions : Nat → List Nat → Option (List Token × List Nat)
  | 0, _ => none
  | fuel + 1, input => do
    let (expression, some rest) ← chunk true .code 0 [] input.length input | none
    let grouped ← group [] [] expression
    _root_.guard (!grouped.isEmpty)
    let (literal, more, tail) ← segment [] rest
    let part := [.punct 46, .word (letters "concat"), .punct 40, .punct 40] ++ expression ++
      [.punct 41, .punct 44, literal, .punct 41]
    if !more then return (part, tail)
    let (calls, endText) ← substitutions fuel tail
    return (part ++ calls, endText)

private def literal (input : List Nat) : Option (List Token × List Nat) := do
  let (head, more, tail) ← segment [] input
  if !more then return ([head], tail)
  let (calls, rest) ← substitutions input.length tail
  return ([.punct 40, head] ++ calls ++ [.punct 41], rest)

-- Check the preceding token before inserting anything. A tag can span
-- whitespace, comments and line terminators. The return line-break gap
-- is retained in the output and still causes automatic semicolon insertion.
private def untagged : List Token → Bool
  | .gap :: rest => untagged rest
  | .word _ :: .punct 46 :: _ => false
  | .word w :: _ => w == letters "return" || w == letters "typeof"
  | .punct n :: _ =>
    [33, 37, 38, 40, 42, 43, 44, 45, 47, 58, 60, 61, 62, 63, 91, 124].contains n
  | _ => false

-- String.raw receives all substitutions before concatenating any of
-- them. Only string arguments enter the scalar reader, so a single
-- concat call models the final, ordered concatenation and capacity test.
private def rawSubstitutions : Nat → List Nat → Option (List Token × List Nat)
  | 0, _ => none
  | fuel + 1, input => do
    let (expression, some rest) ← chunk true .code 0 [] input.length input | none
    let grouped ← group [] [] expression
    _root_.guard (!grouped.isEmpty)
    let (piece, more, tail) ← RawTemplate.segment [] rest
    let arg := [.punct 40] ++ expression ++ [.punct 41, .punct 44, piece]
    if !more then return (arg, tail)
    let (args, rest) ← rawSubstitutions fuel tail
    return (arg ++ .punct 44 :: args, rest)

private def rawLiteral (input : List Nat) : Option (List Token × List Nat) := do
  let (head, more, tail) ← RawTemplate.segment [] input
  if !more then return ([head],tail)
  let (args, rest) ← rawSubstitutions input.length tail
  return ([.punct 40,head,.punct 46,.word (letters "concat"),.punct 40] ++
          args ++ [.punct 41,.punct 41],rest)

private def expand : Nat → Bool → List Token → List Nat → Option (List Token)
  | 0, _, _, _ => none
  | fuel + 1, raw, out, input => do
    let (front, rest) ← chunk false .code 0 [] input.length input
    let before := front.reverse ++ out
    let some body := rest | do
      -- The only String identifier allowed in this mode is the builtin
      -- at a tag site. Reject any other use, including a shadowing binder.
      if raw then _root_.guard (!(before.contains (.word (letters "String"))))
      return before.reverse
    if let .word tag :: .punct 46 :: .word name :: base := before then
      if tag == letters "raw" && name == letters "String" then
        _root_.guard (untagged base)
        let (tokens, tail) ← rawLiteral body
        return ← expand fuel true (tokens.reverse ++ base) tail
    _root_.guard (untagged before)
    let (tokens, tail) ← literal body
    expand fuel raw (tokens.reverse ++ before) tail

-- Hashbang comments are recognized only at the beginning of the file.
private def sourceText : List Nat → List Nat
  | 35 :: 33 :: rest => rest.dropWhile (fun c => !lineEnd c)
  | text => text

-- A plain file needs the extra trivia check only if it contains a
-- questionable separator. Comments and quoted text are not rejected.
private def suspicious : List Nat → Bool
  | [] => false
  | 47 :: _ => true
  | n :: ns => space n &&
    (ns.dropWhile space).head?.any (fun c => c == 47 || c == 61 || c == 63 || c == 46)

private def checkTrivia : List Nat → Bool
  | [] => false
  | n :: ns => n == 92 || n == 0x85 || n == 0x200b ||
      ((n == 63 || n == 60 || n == 62) && suspicious ns) || checkTrivia ns

-- No legacy leading zero forms in strict modules. Numeric separators
-- are legal only between two digits of the same radix.
private def digitAt (base n : Nat) : Bool := (hexDigit n).any (· < base)

private def separators (base : Nat) (previous : Bool) : List Nat → Bool
  | [] => true
  | 95 :: rest => previous && rest.head?.any (digitAt base) && separators base false rest
  | c :: rest => separators base (digitAt base c) rest

private def numeric : Token → Bool
  | .word (48 :: n :: rest) =>
    if decimalDigit n || n == 95 then false
    else if n == 120 || n == 88 then separators 16 false rest
    else if n == 98 || n == 66 then separators 2 false rest
    else if n == 111 || n == 79 then separators 8 false rest
    else separators 10 false (n :: rest)
  | .word w => !numberHead w || separators 10 false w
  | _ => true

private def tokenize (text : List Nat) : Option (List Token) :=
  match Source.lex text with
  | some tokens => do
    if checkTrivia text then
      let _ ← expand (text.length + 1) false [] (sourceText text)
    return tokens
  | none => if text.contains 96 then expand (text.length + 1) false [] (sourceText text) else none

def lex (text : List Nat) : Option (List Token) := do
  let tokens ← tokenize text
  _root_.guard (tokens.all numeric)
  return tokens

theorem ordinary {text : List Nat} {original checked : List Token}
    (ok : Source.lex text = some original) (accepted : lex text = some checked) :
    checked = original := by
  obtain ⟨tokens, valid, equal⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨_, _, equal⟩ := Option.bind_eq_some_iff.mp equal
  cases equal
  rw [tokenize, ok] at valid
  simp only at valid
  split at valid
  · obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp valid
    exact (Option.some.inj eq).symm
  · exact (Option.some.inj valid).symm

end Source.Template

namespace Source

-- Only the ordinary scalar module reader and the matching source
-- occurrence proofs use this entry point. Other grammars still call
-- Source.lex, and their accepted inputs are unchanged.
def programLex (text : List Nat) : Option (List Token) :=
  match lex text with
  | some tokens => some tokens
  | none => if text.contains 96 then Template.lex text else none

theorem programLex_ordinary {text : List Nat} {tokens : List Token}
    (ok : lex text = some tokens) : programLex text = some tokens := by
  rw [programLex, ok]

theorem programLex_template {text : List Nat} {tokens : List Token}
    (failed : lex text = none) (ok : programLex text = some tokens) :
    text.contains 96 ∧ Template.lex text = some tokens := by
  simp only [programLex, failed] at ok
  split at ok
  · exact ⟨by assumption, ok⟩
  · contradiction

end Source
