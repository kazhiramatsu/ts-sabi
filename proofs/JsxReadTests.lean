import JsxRead

namespace JsxReadTests
open ECMA.JSX
set_option maxRecDepth 32000
set_option maxHeartbeats 2000000

private def source (body post : String) (name := "render") (input := "x") :=
  Source.letters (Reader.sourceFactory ++ "\nexport function " ++ name ++ "(" ++ input ++
    ": bigint): bigint {return " ++ body ++ ";}function " ++ name ++ "_ensures(" ++ input ++
    ": bigint, result: bigint): boolean {return " ++ post ++ ";}")

private def target (body post : String) :=
  Source.letters (Reader.emittedFactory ++
    "\nexport function render(x) {return " ++ body ++
    ";}function render_ensures(x, result) {return " ++ post ++ ";}")

private def markup :=
  "<><box {...{value:7n}} value={x} xml:lang=\"ja\">ab{x+1n}<svg:path {...{value:x-1n}}/></box><empty/></>"
private def emitted :=
  "h(Fragment,null,h(\"box\",{value:7n,value:x,\"xml:lang\":\"ja\"},\"ab\",x+1n,h(\"svg:path\",{value:x-1n})),h(\"empty\",null))"
private def post := "result===22n*x+50n && result>22n*x"
private def wrong := "result===22n*x+49n"

example : ProgramCorrect (source markup post) (target emitted post) :=
  program_iff.mp (by decide +kernel)

private def ts := source markup wrong
private def js := target emitted wrong
private theorem read : (readPair ts js).isSome = true := by decide +kernel
private def file := (readPair ts js).get read
private theorem pair : Corresponds ts js file :=
  readPair_iff.mp (Option.some_get read).symm
private theorem found : file.counterexample = some ⟨0, 50⟩ := by decide +kernel
example : Counterexample ts js file ⟨0, 50⟩ := pair.exposes found
example : ¬ProgramCorrect ts js := pair.refuted found

-- A spread of an empty object passes an object, not the null
-- argument used when the element has no attributes.
private def zero := "result===0n"
private def emptyTree := "<><a {...{}}/><a/></>"
private def emptyJS := "h(Fragment,null,h(\"a\",{}),h(\"a\",null))"
example : ProgramCorrect (source emptyTree zero) (target emptyJS zero) :=
  program_iff.mp (by decide +kernel)
example : readPair (source emptyTree zero)
    (target "h(Fragment,null,h(\"a\",null),h(\"a\",null))" zero) = none := by decide +kernel

-- Factory text, binding, postcondition and all children belong to
-- each reader's input, even if an edit leaves this particular result unchanged.
private def changed (s : List Nat) (old next : String) :=
  Source.letters ((String.ofList (s.map Char.ofNat)).replace old next)

#guard readTS (changed ts "a * 2n" "a * 3n") |>.isNone
#guard readJS (changed js "a * 2n" "a * 3n") |>.isNone
#guard readTS (changed ts "Element = bigint" "Element = string") |>.isNone
#guard readJS (changed js "fragment" "other") |>.isNone
#guard readTS (source "<a/>" zero "BigInt") |>.isNone
#guard readTS (source "<a/>" zero "render" "h") |>.isNone
#guard readTS (source "<a/>" zero "render" "Fragment") |>.isNone
#guard readTS (source "<Box/>" zero) |>.isNone
#guard readTS (source "<a.b/>" zero) |>.isNone
#guard readTS (source "<svg:path></path>" zero) |>.isNone
#guard readTS (source "<a><b/></>" zero) |>.isNone
#guard readTS (source "<a value={x} value={1n}/>" zero) |>.isNone
#guard readTS (source "<a {...x}/>" zero) |>.isNone
#guard readTS (source "<a value={y}/>" zero) |>.isNone
#guard readTS (source "<a {...{get value(){return x;}}}/>" zero) |>.isNone
#guard readTS (source "<a onClick={x}/>" zero) |>.isNone
#guard readTS (source "<a>&#x110000;</a>" zero) |>.isNone
#guard readTS (source "<a>&#+1;</a>" zero) |>.isNone
#guard readTS (source "\n<a/>" zero) |>.isNone
#guard readTS (source "<a/>; <b/>" zero) |>.isNone
#guard readJS (target "factory(\"a\",null)" zero) |>.isNone
#guard readJS (target "h(\"a\",null,other(x))" zero) |>.isNone
#guard readJS (target "h(\"a\",null); h(\"b\",null)" zero) |>.isNone
#guard readPair ts (target emitted post) |>.isNone
#guard readPair ts (changed js "svg:path" "svg:other") |>.isNone
#guard readPair ts (changed js "7n,value:x" "x,value:7n") |>.isNone
#guard readPair ts (changed js "7n,value:x" "1n,value:x") |>.isNone
#guard readPair ts (changed js "\"ab\",x+1n" "x+1n,\"ab\"") |>.isNone
#guard readPair ts (changed js "h(Fragment,null" "h(\"fragment\",null") |>.isNone


-- Entity expansion belongs to markup only. UTF-16 surrogate pairs in
-- emitted literals must match raw supplementary scalars in TSX.
private def characters := "<a xml:lang=\"日&amp;\">🙂&#x1F680;{\"&amp;\"}</a>"
private def units :=
  "h(\"a\",{\"xml:lang\":\"\\u65E5&\"},\"\\uD83D\\uDE42\\uD83D\\uDE80\",\"&amp;\")"
private def length := "result===21n"

example : ProgramCorrect (source characters length) (target units length) :=
  program_iff.mp (by decide +kernel)

example : Text.literal (Source.letters "&#xD800;&#55357;&#xDE80;") =
    some [0xd800,0xd83d,0xde80] := by decide +kernel

example : Text.child (Source.letters " a \r\n\t b\n   \n c ") =
    some (Text.encode (Source.letters " a b c ")) := by decide +kernel

example : Text.child (Source.letters "\n  &#32; &nbsp;\n") =
    some [32,32,160] := by decide +kernel

#guard Text.literal (Source.letters "&&amp; &unknown;") == some (Text.encode (Source.letters "&& &unknown;"))
#guard Text.literal (Source.letters "&quot;&apos;&lt;&gt;") == some [34,39,60,62]
#guard Text.literal (Source.letters "&#1114112;") == none
#guard Text.literal (Source.letters "&#x;") == none
#guard readPair (source characters length) (target (units.replace "\\uDE42" "\\uDE43") length) |>.isNone
#guard readPair (source characters length) (target (units.replace "&amp;" "&") length) |>.isNone
#guard readPair (source "<a>{\"&#65;\"}</a>" zero) (target "h(\"a\",null,\"A\")" zero) |>.isNone
#guard readPair (source "<a xml:lang={\"&amp;\"}/>" zero)
  (target "h(\"a\",{\"xml:lang\":\"&\"})" zero) |>.isNone
#guard readJS (target "h(\"a\",null,\"\\u0G00\")" zero) |>.isNone

end JsxReadTests
