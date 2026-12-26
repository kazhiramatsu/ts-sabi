import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

const inputs = [-340282366920938463463374607431768211457n,-5n,-2n,0n,1n,3n,5n,340282366920938463463374607431768211457n];

const factory = `declare global {
    namespace JSX {
        type Element = bigint;
        interface IntrinsicElements { [name: string]: { value?: bigint; "xml:lang"?: string }; }
    }
}

function h(tag: string, props: { value?: bigint; "xml:lang"?: string } | null, ...children: (bigint | string)[]): bigint {
    return children.reduce<bigint>((a, b) => a * 2n + (typeof b === "string" ? BigInt(b.length) : b),
        (props?.value ?? 0n) + BigInt(props?.["xml:lang"]?.length ?? 0));
}

const Fragment = "fragment";
`;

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

const cases = [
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

function compile(dir, [expression, post, fixture], i) {
  const name = fixture ?? "use";
  const ts = factory + `
export function ${name}(x: bigint): bigint {
    return ${expression};
}

function ${name}_ensures(x: bigint, result: bigint): boolean {
    return result === ${post};
}
`;
  if (fixture && readFileSync(new URL("../jsx/" + fixture + ".tsx", import.meta.url), "utf8") !== ts) {
    throw Error("Unexpected JSX fixture " + fixture);
  }
  const stem = join(dir, "jsx-" + i);
  writeFileSync(stem + ".tsx", ts);
  // Each module declares its own global JSX.Element type.
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--jsx", "react", "--jsxFactory", "h", "--jsxFragmentFactory", "Fragment",
    "--typeRoots", join(dir, "empty"), "--outDir", dir, stem + ".tsx"]);
  return stem;
}

// Instrument a second copy of each fixed output. Tap every property
// initializer before the object literal can overwrite that property.
// Keep the exact factory in the execution path, recording its arguments.
const observer = `
export const events = [];
function item(v) {
  if (typeof v === "bigint") return "n(" + v + ")";
  if (typeof v === "string") {
    const units = Array.from({ length: v.length }, (_, i) => v.charCodeAt(i));
    return "s(" + units.join(".") + ")";
  }
  throw Error("Unexpected child or field");
}
function tap(key, arg) {
  events.push(key + "=" + item(arg));
  return arg;
}
function h(tag, props, ...children) {
  const answer = original(tag, props, ...children);
  if (props !== null && Object.keys(props).some(k => k !== "value" && k !== "xml:lang")) {
    throw Error("Unexpected attribute");
  }
  const field = k => Object.hasOwn(props, k) ? item(props[k]) : "-";
  const object = props === null ? "null" : "{" + field("value") + "," + field("xml:lang") + "}";
  events.push(tag + object + "[" + children.map(item).join(",") + "]=" + answer);
  return answer;
}
`;

function instrument(js) {
  return observer + js.replace("function h(", "function original(")
    .replace(/(value|"xml:lang"): ([^,}\r\n]+?)(?=,| ?})/g, (_, field, expr) => {
      const key = field === "value" ? '"value"' : field;
      return field + ": tap(" + key + ", " + expr + ")";
    });
}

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
      if (ok !== (name !== "broken")) throw Error("Unexpected postcondition in case " + i);
      actual.push([i, x, answer, ok, traced.events.join("|")].join(" "));
    }
  }
  compare(actual, modeled, "JSX attributes, factory arguments, calls and contracts");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
