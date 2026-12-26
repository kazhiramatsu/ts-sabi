import SourceTokens

/- JSX text and attribute literals use character references. Braced
   expressions and emitted JS strings use ordinary JS escapes instead.
   All runtime strings are sequences of UTF-16 code units, including
   any unpaired surrogate explicitly present in a numeric reference.
   The named references are the HTML 4 table plus XML apos, grouped by
   initial byte. Names are case sensitive. -/
namespace ECMA.JSX.Text
open Source

abbrev Units := List UInt16

def encode (s : List Nat) : Units := s.flatMap codeUnits

theorem width (s : List Nat) :
    (encode s).length = s.length + (s.filter (fun c => decide (0x10000 ≤ c))).length := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    simp only [encode, List.flatMap_cons, List.length_append, codeUnits_width,
      List.length_cons, List.filter_cons] at *
    split <;> rename_i h
    · simp only [Nat.not_le.mpr h, decide_false, Bool.false_eq_true, ite_false]
      omega
    · simp only [Nat.le_of_not_gt h, decide_true, ite_true, List.length_cons]
      omega

private def names : Nat → List (String × Nat)
  | 65 => [("AElig", 198), ("Aacute", 193), ("Acirc", 194), ("Agrave", 192), ("Alpha", 913),
      ("Aring", 197), ("Atilde", 195), ("Auml", 196)]
  | 66 => [("Beta", 914)]
  | 67 => [("Ccedil", 199), ("Chi", 935)]
  | 68 => [("Dagger", 8225), ("Delta", 916)]
  | 69 => [("ETH", 208), ("Eacute", 201), ("Ecirc", 202), ("Egrave", 200), ("Epsilon", 917),
      ("Eta", 919), ("Euml", 203)]
  | 71 => [("Gamma", 915)]
  | 73 => [("Iacute", 205), ("Icirc", 206), ("Igrave", 204), ("Iota", 921), ("Iuml", 207)]
  | 75 => [("Kappa", 922)]
  | 76 => [("Lambda", 923)]
  | 77 => [("Mu", 924)]
  | 78 => [("Ntilde", 209), ("Nu", 925)]
  | 79 => [("OElig", 338), ("Oacute", 211), ("Ocirc", 212), ("Ograve", 210), ("Omega", 937),
      ("Omicron", 927), ("Oslash", 216), ("Otilde", 213), ("Ouml", 214)]
  | 80 => [("Phi", 934), ("Pi", 928), ("Prime", 8243), ("Psi", 936)]
  | 82 => [("Rho", 929)]
  | 83 => [("Scaron", 352), ("Sigma", 931)]
  | 84 => [("THORN", 222), ("Tau", 932), ("Theta", 920)]
  | 85 => [("Uacute", 218), ("Ucirc", 219), ("Ugrave", 217), ("Upsilon", 933), ("Uuml", 220)]
  | 88 => [("Xi", 926)]
  | 89 => [("Yacute", 221), ("Yuml", 376)]
  | 90 => [("Zeta", 918)]
  | 97 => [("aacute", 225), ("acirc", 226), ("acute", 180), ("aelig", 230), ("agrave", 224),
      ("alefsym", 8501), ("alpha", 945), ("amp", 38), ("and", 8743), ("ang", 8736), ("apos", 39),
      ("aring", 229), ("asymp", 8776), ("atilde", 227), ("auml", 228)]
  | 98 => [("bdquo", 8222), ("beta", 946), ("brvbar", 166), ("bull", 8226)]
  | 99 => [("cap", 8745), ("ccedil", 231), ("cedil", 184), ("cent", 162), ("chi", 967),
      ("circ", 710), ("clubs", 9827), ("cong", 8773), ("copy", 169), ("crarr", 8629),
      ("cup", 8746), ("curren", 164)]
  | 100 => [("dArr", 8659), ("dagger", 8224), ("darr", 8595), ("deg", 176), ("delta", 948),
      ("diams", 9830), ("divide", 247)]
  | 101 => [("eacute", 233), ("ecirc", 234), ("egrave", 232), ("empty", 8709), ("emsp", 8195),
      ("ensp", 8194), ("epsilon", 949), ("equiv", 8801), ("eta", 951), ("eth", 240),
      ("euml", 235), ("euro", 8364), ("exist", 8707)]
  | 102 => [("fnof", 402), ("forall", 8704), ("frac12", 189), ("frac14", 188), ("frac34", 190),
      ("frasl", 8260)]
  | 103 => [("gamma", 947), ("ge", 8805), ("gt", 62)]
  | 104 => [("hArr", 8660), ("harr", 8596), ("hearts", 9829), ("hellip", 8230)]
  | 105 => [("iacute", 237), ("icirc", 238), ("iexcl", 161), ("igrave", 236), ("image", 8465),
      ("infin", 8734), ("int", 8747), ("iota", 953), ("iquest", 191), ("isin", 8712),
      ("iuml", 239)]
  | 107 => [("kappa", 954)]
  | 108 => [("lArr", 8656), ("lambda", 955), ("lang", 9001), ("laquo", 171), ("larr", 8592),
      ("lceil", 8968), ("ldquo", 8220), ("le", 8804), ("lfloor", 8970), ("lowast", 8727),
      ("loz", 9674), ("lrm", 8206), ("lsaquo", 8249), ("lsquo", 8216), ("lt", 60)]
  | 109 => [("macr", 175), ("mdash", 8212), ("micro", 181), ("middot", 183), ("minus", 8722),
      ("mu", 956)]
  | 110 => [("nabla", 8711), ("nbsp", 160), ("ndash", 8211), ("ne", 8800), ("ni", 8715),
      ("not", 172), ("notin", 8713), ("nsub", 8836), ("ntilde", 241), ("nu", 957)]
  | 111 => [("oacute", 243), ("ocirc", 244), ("oelig", 339), ("ograve", 242), ("oline", 8254),
      ("omega", 969), ("omicron", 959), ("oplus", 8853), ("or", 8744), ("ordf", 170),
      ("ordm", 186), ("oslash", 248), ("otilde", 245), ("otimes", 8855), ("ouml", 246)]
  | 112 => [("para", 182), ("part", 8706), ("permil", 8240), ("perp", 8869), ("phi", 966),
      ("pi", 960), ("piv", 982), ("plusmn", 177), ("pound", 163), ("prime", 8242),
      ("prod", 8719), ("prop", 8733), ("psi", 968)]
  | 113 => [("quot", 34)]
  | 114 => [("rArr", 8658), ("radic", 8730), ("rang", 9002), ("raquo", 187), ("rarr", 8594),
      ("rceil", 8969), ("rdquo", 8221), ("real", 8476), ("reg", 174), ("rfloor", 8971),
      ("rho", 961), ("rlm", 8207), ("rsaquo", 8250), ("rsquo", 8217)]
  | 115 => [("sbquo", 8218), ("scaron", 353), ("sdot", 8901), ("sect", 167), ("shy", 173),
      ("sigma", 963), ("sigmaf", 962), ("sim", 8764), ("spades", 9824), ("sub", 8834),
      ("sube", 8838), ("sum", 8721), ("sup", 8835), ("sup1", 185), ("sup2", 178), ("sup3", 179),
      ("supe", 8839), ("szlig", 223)]
  | 116 => [("tau", 964), ("there4", 8756), ("theta", 952), ("thetasym", 977), ("thinsp", 8201),
      ("thorn", 254), ("tilde", 732), ("times", 215), ("trade", 8482)]
  | 117 => [("uArr", 8657), ("uacute", 250), ("uarr", 8593), ("ucirc", 251), ("ugrave", 249),
      ("uml", 168), ("upsih", 978), ("upsilon", 965), ("uuml", 252)]
  | 119 => [("weierp", 8472)]
  | 120 => [("xi", 958)]
  | 121 => [("yacute", 253), ("yen", 165), ("yuml", 255)]
  | 122 => [("zeta", 950), ("zwj", 8205), ("zwnj", 8204)]
  | _ => []

def named : List Nat → Option Nat
  | [] => none
  | c :: cs => ((names c).find? (fun p => letters p.1 == c :: cs)).map Prod.snd

private def digits (base acc : Nat) : List Nat → Option Nat
  | [] => some acc
  | c :: cs => do
    let v ← hexDigit c
    _root_.guard (v < base && acc * base + v ≤ 0x10ffff)
    digits base (acc * base + v) cs

def reference : List Nat → Option Nat
  | 35 :: 120 :: c :: cs => digits 16 0 (c :: cs)
  | 35 :: c :: cs => digits 10 0 (c :: cs)
  | s => named s

private def afterAmp (s : List Nat) : Option (List Nat) := do
  let (name, rest) := s.span (· != 59)
  if rest.isEmpty then return 38 :: s
  if let some v := reference name then return v :: rest.tail
  -- Malformed or out-of-range numeric references are outside the
  -- fragment. An unknown named reference remains literal.
  _root_.guard (name.head? != some 35)
  return 38 :: s

def expand (s : List Nat) : Option (List Nat) := do
  let first :: tail := s.splitOn 38 | none
  return first ++ (← tail.mapM afterAmp).flatten

def scalar (c : Nat) : Bool := c ≤ 0x10ffff && !(0xd800 ≤ c && c ≤ 0xdfff)

def literal (s : List Nat) : Option Units := do
  _root_.guard (s.all scalar)
  return encode (← expand s)

theorem literal_width {s decoded : List Nat} (ok : s.all scalar = true)
    (hit : expand s = some decoded) :
    (literal s).map List.length =
      some (decoded.length + (decoded.filter (fun c => decide (0x10000 ≤ c))).length) := by
  simp [literal, ok, hit, _root_.guard, width]

-- Whitespace is processed on raw text, before any character reference
-- can contribute a space or a line terminator. CR LF may create an
-- empty intermediate line, which is discarded just like any blank line.
private def lines (first : Bool) : List (List Nat) → List (List Nat)
  | [] => []
  | s :: rest =>
    let a := if first then s else s.dropWhile space
    let b := if rest.isEmpty then a else (a.reverse.dropWhile space).reverse
    let more := lines false rest
    if b.isEmpty then more else b :: more

def normalized (s : List Nat) := lines true (s.splitOnP lineEnd)

def child (s : List Nat) : Option Units := do
  _root_.guard (s.all fun c => c != 62 && c != 125)
  return List.intercalate [32] (← (normalized s).mapM literal)


theorem no_reference {s : List Nat} (literalText : 38 ∉ s) : expand s = some s := by
  simp [expand, List.splitOn_eq_singleton literalText]

private theorem beforeSemi {name : List Nat} (stop : 59 ∉ name) (acc : List Nat) :
    List.span.loop (· != 59) (name ++ [59]) acc = (acc.reverse ++ name,[59]) := by
  induction name generalizing acc with
  | nil => simp [List.span.loop]
  | cons c cs ih =>
    simp only [List.mem_cons, not_or] at stop
    have keep : (c != 59) = true := bne_iff_ne.mpr (Ne.symm stop.1)
    simp [List.span.loop, keep, ih stop.2]

theorem expand_reference {name : List Nat} {n : Nat}
    (amp : 38 ∉ name) (semi : 59 ∉ name) (found : reference name = some n) :
    expand (38 :: (name ++ [59])) = some [n] := by
  have isolated : 38 ∉ name ++ [59] := by simp [amp]
  have split : (name ++ [59]).span (· != 59) = (name, [59]) := by
    simpa [List.span] using beforeSemi semi []
  have decoded : afterAmp (name ++ [59]) = some [n] := by
    simp [afterAmp, split, found]
  simp [expand, List.splitOn_cons_eq_ite_modifyHead, List.splitOn_eq_singleton isolated,
    List.mapM_cons, decoded]

theorem reference_width {name : List Nat} {n : Nat}
    (amp : 38 ∉ name) (semi : 59 ∉ name) (found : reference name = some n)
    (ok : name.all scalar = true) :
    (literal (38 :: (name ++ [59]))).map List.length =
      some (if n < 0x10000 then 1 else 2) := by
  have valid : (38 :: (name ++ [59])).all scalar = true := by
    simp [ok, show scalar 38 = true by rfl, show scalar 59 = true by rfl]
  simp [literal, valid, _root_.guard, expand_reference amp semi found,
    encode, codeUnits_width]

theorem inline_text {s : List Nat} (inline : ∀ c ∈ s, lineEnd c = false)
    (plain : (s.all fun c => c != 62 && c != 125) = true) :
    child s = literal s := by
  have one : s.splitOnP lineEnd = [s] := List.splitOnP_eq_singleton inline
  cases s with
  | nil => rfl
  | cons c cs =>
    have same : normalized (c :: cs) = [c :: cs] := by
      simp [normalized, one, lines]
    simp only [child, plain, same, List.mapM_cons]
    cases literal (c :: cs) <;> simp [_root_.guard]

end ECMA.JSX.Text
