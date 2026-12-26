import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, runLean } from "./runner.mjs";
import { inputs, factory, nullable, dispatch, nested, childNumber, withReducer, withBodies, compile, instrument } from "./jsx-support.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

const negative = nullable.replace("a * 2n", "a * -3n").replace("? 1n :", "? -2n :");
const triple = factory.replace("a * 2n", "a * 3n");
const zero = nullable.replace("a * 2n", "a * 0n").replace("? 1n :", "? 0n :");

const ui = dispatch + "\nconst UI = { Score };\n";
const generic = dispatch.replace("Score(props: { value: bigint })", "Score<T extends bigint>(props: { value: T })");
const member = generic + "\nconst UI = { Score };\n";
const flags = factory
  .replaceAll('value?: bigint; "xml:lang"?: string', 'value?: bigint; "xml:lang"?: string; active?: boolean')
  .replace("?.length ?? 0));", "?.length ?? 0) + (props?.active ? 1n : 0n));");

// Cover the complete HTML 4 + XML named reference set in one text node.
const names = `AElig Aacute Acirc Agrave Alpha Aring Atilde Auml Beta Ccedil Chi Dagger Delta ETH Eacute Ecirc
Egrave Epsilon Eta Euml Gamma Iacute Icirc Igrave Iota Iuml Kappa Lambda Mu Ntilde Nu OElig
Oacute Ocirc Ograve Omega Omicron Oslash Otilde Ouml Phi Pi Prime Psi Rho Scaron Sigma THORN Tau
Theta Uacute Ucirc Ugrave Upsilon Uuml Xi Yacute Yuml Zeta aacute acirc acute aelig agrave
alefsym alpha amp and ang apos aring asymp atilde auml bdquo beta brvbar bull cap ccedil cedil
cent chi circ clubs cong copy crarr cup curren dArr dagger darr deg delta diams divide eacute
ecirc egrave empty emsp ensp epsilon equiv eta eth euml euro exist fnof forall frac12 frac14
frac34 frasl gamma ge gt hArr harr hearts hellip iacute icirc iexcl igrave image infin int iota
iquest isin iuml kappa lArr lambda lang laquo larr lceil ldquo le lfloor lowast loz lrm lsaquo
lsquo lt macr mdash micro middot minus mu nabla nbsp ndash ne ni not notin nsub ntilde nu oacute
ocirc oelig ograve oline omega omicron oplus or ordf ordm oslash otilde otimes ouml para part
permil perp phi pi piv plusmn pound prime prod prop psi quot rArr radic rang raquo rarr rceil
rdquo real reg rfloor rho rlm rsaquo rsquo sbquo scaron sdot sect shy sigma sigmaf sim spades
sub sube sum sup sup1 sup2 sup3 supe szlig tau there4 theta thetasym thinsp thorn tilde times
trade uArr uacute uarr ucirc ugrave uml upsih upsilon uuml weierp xi yacute yen yuml zeta zwj
zwnj`.split(/\s+/);
if (new Set(names).size !== 253) throw Error("Unexpected JSX entity count");
const references = names.map(name => "&" + name + ";").join("");

const privateMember = withBodies(generic + nested.slice(dispatch.length))
  .replace("<Score value=", "<UI.Score<bigint> value=") + "\nconst UI = { Score, Shift };\n";
const weightedBodies = withBodies(nested).replace("a * 2n", "a * -3n").replace("? 1n :", "? -5n :");
const bodyText = nested
  .replace("return props.value * 3n + 2n;", "return <a value={props.value}>a&amp;b</a>;")
  .replace("return props.value - 5n;", "return <Score value={-props.value}/>;");
const custom = "-2n * a + 3n * " + childNumber + " - 7n";
const unicode = "<box value={x}>{x + 1n}🙂</box>";
const cases = [
  [unicode, "7n - 2n * x", "reducer", withReducer(factory, custom)],
  [unicode, "x", undefined, withReducer(factory, "a")],
  [unicode, "-4n", undefined, withReducer(factory, "-4n")],
  [unicode, "4n * x", undefined, withReducer(factory, "2n * a + " + childNumber + " - " + childNumber)],
  [unicode, "-5n", undefined, withReducer(factory, "a + a - " + childNumber + " * 2n + 1n")],
  [unicode, "-1n", undefined, withReducer(factory, "a - a + " + childNumber + " - 3n")],
  ["<box active value={x}>{x}</box>", "x - 9n", undefined, withReducer(flags, custom)],
  ["<><box value={x}/><box {...{}}/></>", "11n - 6n * x", undefined, withReducer(nullable, custom)],
  [`<UI.Shift value={x}/>`, "x - 5n", undefined, privateMember],
  [`<Shift value={x}/>`, "x + 10n", undefined, weightedBodies],
  [`<Shift value={x}/>`, "-2n * x + 3n", undefined, bodyText],
  [`<Shift value={x}><Score value={x + 1n}/><Score value={2n}/></Shift>`, "10n * x + 13n", "componentBody", withBodies(nested)],
  [`<UI.Score<bigint> value={x}>{...[x + 1n, x - 1n]}</UI.Score>`, "21n * x + 5n", "member", member],
  [`<UI.Score<bigint> value={x}>{...[x + 1n, x - 1n]}</UI.Score>`, "21n * x + 4n", "memberBroken", member],
  [`<box active value={x}>{...[x + 1n, x - 1n]}</box>`, "7n * x + 5n", "flags", flags],
  [`<box value=<><badge value={x}/>ok</>>{x}</box>`, "5n * x + 4n", "attribute", factory],
  [`<UI.Score value={x} />`, "3n * x + 2n", undefined, ui],
  [`<Score<bigint> value={x} />`, "3n * x + 2n", undefined, generic],
  [`<a value={x} active />`, "x + 1n", undefined, flags],
  [`<a>{...[x, x + 1n]}</a>`, "3n * x + 1n"],
  [`<a>{...[]}{x}{/* <b/> } */}</a>`, "x"],
  [`<a value=<b value={x}/>>{x}</a>`, "3n * x"],
  [`<a value=<>{x}text</> />`, "2n * x + 4n"],
  [`<a value={<>{x}text</>} />`, "2n * x + 4n"],
  [`<box active={false} value={x}>{...[x, x + 1n]}</box>`, "7n * x + 1n", undefined, flags],
  [`<box {...{ active: false }} active>{x}</box>`, "x + 2n", undefined, flags],
  [`<box value={(<a value={x} />)}><b value={x}/></box>`, "3n * x"],
  [`<a>{// empty child
}{x}</a>`, "x"],
  [`<><a {...{}}/><a/>{x}</>`, "x + 10n", "presence", nullable],
  [`<><a/><a {...{}}/>{x}</>`, "x + 12n", undefined, nullable],
  [`<Score value={x}><box value={x + 1n}/></Score>`, "9n * x + 5n", "components", dispatch],
  [`<Score value={x}><box value={x + 1n}/></Score>`, "9n * x + 6n", "componentsBroken", dispatch],
  [`(
        <Score value={x}>
            {<box value={x + 1n} />}
            {}
        </Score>
    )`, "9n * x + 5n", undefined, dispatch],
  [`<Shift value={x}><Score value={x + 1n}/><Score value={2n}/></Shift>`, "10n * x + 13n", "nested", nested],
  [`<><a value={x} /><b /><c {...{}}/></>`, "9n * x + 60n", undefined, negative],
  [`<a value={x}>{x + 1n}</a>`, "4n * x + 1n", undefined, triple],
  [`<><a value={x}/><b /></>`, "0n", undefined, zero],
  [`<Score value={x}>{(<Score value={x + 1n}/>)}{"🙂"}</Score>`, "30n * x + 38n", undefined, dispatch],
  ["<box value={x} xml:lang=\"日&amp;🙂\">日本語😀&amp;&#127759;&#x1F680;&#xD800;{\"あ🚃\\n\"}{\"&amp;\"}</box>","8n * x + 89n","unicode"],
  ["<box xml:lang=\"&#x1f31f;日\">\r\n \t日本　\r\n\t🚀&nbsp; &amp; &quot; &apos; &lt; &gt; &#x1F640;\r\n   {x}\u2028文 🔥\u2029</box>","2n * x + 104n"],
  ["<a>" + references + "</a>", "253n"],
  ["<box xml:lang=\"&amp;\">{\"&amp;\"}</box>","7n"],
  ["<box xml:lang={\"&amp;\"}>&amp;</box>","11n"],
  ["<a>{\"\\uD800\\uD83D\\uDE80\"}</a>","3n"],
  ["<a>   </a>","3n"],
  ["<a>\n\t　 \n</a>","0n"],
  ["<a>&&amp; &unknown;</a>","12n"],
  ["<a xml:lang=\"a>b\">{\"}\"}</a>","7n"],
  [`<><box {...{ value: 7n }} value={x} xml:lang="ja">ab{x + 1n}<svg:path {...{ value: x - 1n }} /></box><empty /></>`, "22n * x + 50n", "render"],
  [`<><box {...{ value: 7n }} value={x} xml:lang="ja">ab{x + 1n}<svg:path {...{ value: x - 1n }} /></box><empty /></>`, "22n * x + 49n", "broken"],
  [`<a/>`, "0n"],
  [`<></>`, "0n"],
  [`<a value={x}/>`, "x"],
  [`<box xml:lang="ja">{x}ab<svg:path value={x + 1n}/></box>`, "5n * x + 21n"],
  [`<><a value={x} /><b value={x + 2n} /><c>{x + 3n}</c></>`, "7n * x + 7n"],
  [`<svg:path {...{ "xml:lang": "fr", value: 7n }} value={x} xml:lang="en-US"><a/> <b/></svg:path>`, "8n * x + 42n"],
  [`<box xml:lang="en-US">
        a b
        c!
        {x}
        <svg:path />
        more
    </box>`, "4n * x + 132n"],
  [`<box value={-x}>{x + 1n}{"abc"}{x - 2n}</box>`, "8n - 3n * x"],
  [`<><first value={x} /><last value={x + 1n} /></>`, "3n * x + 1n"],
  [`<><last value={x + 1n} /><first value={x} /></>`, "3n * x + 2n"],
  [`<div {...{ value: x }} {...{ value: x + 1n }} />`, "x + 1n"],
  [`<my-box value={x}><child value={-x}>z</child>ok</my-box>`, "4n"],
];

const dir = mkdtempSync(join(tmpdir(), "ts-verify-jsx-"));
try {
  mkdirSync(join(dir, "empty"));
  const paths = cases.map((row, i) => compile(dir, row, i));
  const modeled = runLean("JsxCases.lean", paths);
  const actual = [];
  for (const [i, stem] of paths.entries()) {
    const name = cases[i][2] ?? "use";
    const js = readFileSync(stem + ".js", "utf8") + "\nexport { " + name + "_ensures as check };\n";
    writeFileSync(stem + ".mjs", js);
    writeFileSync(stem + "-trace.mjs", instrument(js));
    const normal = await import(pathToFileURL(stem + ".mjs"));
    const traced = await import(pathToFileURL(stem + "-trace.mjs"));
    for (const x of inputs) {
      traced.events.length = 0;
      const answer = normal[name](x);
      const ok = normal.check(x, answer);
      if (typeof answer !== "bigint" || answer !== traced[name](x)) throw Error("Probe changed result");
      if (ok !== (name !== "broken" && !name.endsWith("Broken"))) throw Error("Unexpected postcondition in case " + i);
      actual.push([i, x, answer, ok, traced.events.join("|")].join(" "));
    }
  }
  compare(actual, modeled, "JSX attributes, factory arguments, calls and contracts");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
