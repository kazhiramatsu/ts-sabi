import RegExpPositionExact

namespace ECMA.RegExp.Position
open JSText Index

open Source

set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

private def moduleJS (expr : String) (spec : String := "(n >= 0) === /a/.test(t)") :=
  letters ("export function f(s){return " ++ expr ++ ";}\n" ++
    "function f_ensures(t,n){return " ++ spec ++ ";}")

private def source := letters
  "export function f(s:string):number{return /(?<tag>a)/.exec(s)?.index ?? -1;}
   function f_ensures(t:string,n:number):boolean{return (n >= 0) === /a/.test(t);}"

private def expression := "/(?<tag>a)/.exec(s)?.index ?? -1"

example : (readPair source (moduleJS expression)).map File.names =
    some [letters "tag"] := by decide +kernel

example : readPair source (moduleJS "/(?<x>a)/.exec(s)?.index ?? -1") = none := by decide +kernel
example : readPair source (moduleJS "s.match(/(?<tag>a)/)?.index ?? -1") = none := by decide +kernel
example : readPair source (moduleJS expression "(n === 0) === /a/.test(t)") = none := by decide +kernel
example : readJS source = none := by decide +kernel
example : readTS (moduleJS expression) = none := by decide +kernel

example :
    ["\n/a/.exec(s)?.index ?? -1", "/a/.exec(s).index ?? -1", "/a/.exec(s)?.index || -1",
     "/a/.exec(s)?.index ?? 0", "/a/.exec(s)?.index ?? -1n", "/a/.exec(s)?.index ?? -10",
     "/a/.exec(s)?.index ? ? -1", "/a/.exec(s)? .index ?? -1", "/a/.exec(s)?.length ?? -1",
     "/a/.exec(t)?.index ?? -1", "/a/.exec(s,t)?.index ?? -1", "t.match(/a/)?.index ?? -1",
     "s.match(/a/g)?.index ?? -1", "/a/y.exec(s)?.index ?? -1", "/a/ii.exec(s)?.index ?? -1",
     "/(?<tag>a)/.exec(s)?.groups?.tag ?? -1", "/a/.exec(s)?.index ?? -1; return 0"
    ].all (fun e => (readJS (moduleJS e)).isNone) = true := by decide +kernel

example :
    ["(n > = 0) === /a/.test(t)", "(n >= 0) == /a/.test(t)", "(n === 1) === /a/.test(t)",
     "(n >= 0) === /a/g.test(t)", "(n >= 0) === /a/.test(n)", "(n >= 0) === /a/.test(t,t)",
     "(n < 0) === /a/.test(t) || true", "\n(n >= 0) === /a/.test(t)"
    ].all (fun p => (readJS (moduleJS expression p)).isNone) = true := by decide +kernel

-- Names never replace source text inside a bracket or escaped parenthesis.
example : (Groups.normalize (letters "[(?<a>]\\(?<b>(?<c>d)")).map Groups.Body.names =
    some [letters "c"] := by decide +kernel
example : (Groups.normalize (letters "(?<=a)(?<!b)(?<c>d)")).map Groups.Body.chars =
    some (letters "(?<=a)(?<!b)(?:d)") := by decide +kernel

example :
    ["/(?<a>x)(?<a>y)/", "/(?<a>x)|(?<a>y)/", "/(?<>x)/", "/(?<3x>a)/", "/(?<é>a)/u",
     "/(?<a b>a)/", "/(?<a->x)/", "/(?<a>x)\\k<a>/", "/(?<a>x)\\1/", "/(?<a>x)\\1/u",
     "/(?<\\u0061>x)/u", "/(?<x>a/"
    ].all (fun raw => (Parser.literal (letters raw)).isNone) = true := by decide +kernel

example : (Parser.literal (letters "/(?<$_2>a)(?<_x>b)/")).map (fun e => e.2.1) =
    some [letters "$_2",letters "_x"] := by decide +kernel

example : (readJS (moduleJS expression "(n !== -1) === /(?<rhs>a)/.test(t)")).map
    File.postNames = some [letters "rhs"] := by decide +kernel

end ECMA.RegExp.Position
