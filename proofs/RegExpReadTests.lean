import RegExpExact

namespace ECMA.RegExp
open JSText

open Source

set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

-- Both readers fail closed. In particular, a misplaced line terminator
-- cannot turn a JavaScript return of undefined into a Boolean result.
private def moduleJS (expr : String) (spec : String := "y === /a/.test(s)") : List Nat :=
  letters ("export function f(s){return " ++ expr ++ "}\n" ++
    "function f_ensures(s,y){return " ++ spec ++ "}")

private def moduleTS : List Nat := letters
  "export function f(s:string):boolean{return /a/.test(s)}
   function f_ensures(s:string,y:boolean):boolean{return y === /a/.test(s)}"

example : (readPair moduleTS (moduleJS "/a/.test(s)")).isSome = true := by decide +kernel
example : readPair moduleTS (moduleJS "/b/.test(s)") = none := by decide +kernel
example : readPair moduleTS (moduleJS "/a/.test(s)" "y !== /a/.test(s)") = none := by decide +kernel
example : readTS (moduleJS "/a/.test(s)") = none := by decide +kernel
example : readJS moduleTS = none := by decide +kernel
example : readJS (moduleJS "/a/.test(s)" "y == = /a/.test(s)") = none := by decide +kernel
example : readJS (moduleJS "/a/.test(s)" "y === /a/.test(y)") = none := by decide +kernel
example : readJS (moduleJS "/a/.test(s)" "\ny === /a/.test(s)") = none := by decide +kernel

example :
    ["/a/g", "/a/y", "/a/ii", "/a/mm", "/a/d", "/a/uu", "/a/v", "/a/ss",
     "/(?=a)+/", "/(?<!b){3}a/", "/(a)\\1/", "/\\b+/", "/\\p{L}/u",
     "/[a-\\d]/", "/[z-a]/", "/[/", "/(a/", "/a)/", "/a{3,1}/", "/a{1,x}/",
     "/a{500000000}/", "/a**/", "/^+/", "/\\012/", "/\\xQ0/", "/\\u{1F600}/",
     "//", "/*x*/", "/a\nb/", "/a\\\rb/", "/a\u2028b/", "\n/a/", " \r /a/",
     "/*\n*/ /a/", "/a/ /* comment */"
    ].all (fun p => (readJS (moduleJS (p ++ ".test(s)"))).isNone) = true := by decide +kernel

example :
    ["/a/.test(t)", "/a/.exec(s)", "/a/.test(s,s)", "/a/[\"test\"](s)",
     "/a/.test(s); return true;", "/a/.test(s) || true", "/a/.test(s) && false",
     "new RegExp(\"a\").test(s)", "s.match(/a/) !== null"
    ].all (fun p => (readJS (moduleJS p)).isNone) = true := by decide +kernel

-- Multicode-unit literals and their escapes are decoded independently.
example : (Reader.literal (letters "/😀/")).map Prod.fst =
    (Reader.literal (letters "/\\uD83D\\uDE00/")).map Prod.fst := by decide +kernel

-- Repeating a nullable body may consume arbitrarily many units, but cannot
-- introduce an empty loop that changes the Boolean result.
example : (readJS (moduleJS "/^(a?)*$/.test(s)" "y === /^a*$/.test(s)")).map
    File.decideAll = some true := by decide +kernel

example : (readJS (moduleJS "/^a{10}$/.test(s)" "y === /^a{11}$/.test(s)")).bind
    File.findExact = some (List.replicate 10 97) := by decide +kernel


-- Recognition limits fail before any decision can be made.
example : Reader.literal (47 :: List.replicate 1025 97 ++ [47]) = none := by decide +kernel
example : readJS (moduleJS "/a{64}/.test(s)") = none := by decide +kernel
example : readJS (moduleJS "/[a-z]{32}/.test(s)") = none := by decide +kernel
example : readJS (moduleJS "/((a{5}){5}){5}/.test(s)") = none := by decide +kernel

end ECMA.RegExp
