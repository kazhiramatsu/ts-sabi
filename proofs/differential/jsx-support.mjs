import { readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { compiler, run } from "./runner.mjs";

export const inputs = [-340282366920938463463374607431768211457n,-5n,-2n,0n,1n,3n,5n,340282366920938463463374607431768211457n];

export const factory = `declare global {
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

export const nullable = factory.replace(
  '(props?.value ?? 0n) + BigInt(props?.["xml:lang"]?.length ?? 0)',
  'props === null ? 1n : (props.value ?? 0n) + BigInt(props["xml:lang"]?.length ?? 0)');
export const dispatch = nullable
  .replace("tag: string", "tag: string | ((props: { value: bigint }) => bigint)")
  .replace("return children.reduce", "const total = children.reduce")
  .replace("0));\n}", '0));\n    return typeof tag === "string" ? total : tag({ value: total });\n}') + `
function Score(props: { value: bigint }): bigint {
    return props.value * 3n + 2n;
}
`;
export const nested = dispatch + `
function Shift(props: { value: bigint }): bigint {
    return props.value - 5n;
}
`;

export const childNumber = '(typeof b === "string" ? BigInt(b.length) : b)';

export function withReducer(source, expression) {
  const initial = "a * 2n + " + childNumber;
  if (!source.includes(initial)) throw Error("Expected the stock reducer");
  return source.replace(initial, expression);
}

export function withBodies(source) {
  return source
    .replace("return props.value * 3n + 2n;", "return <badge value={props.value}><small value={props.value + 2n}/></badge>;")
    .replace("return props.value - 5n;", "return <row value={-props.value - 2n}><Score value={props.value - 1n}/></row>;");
}

export function compile(dir, [expression, post, fixture, prelude = factory], i, name = fixture ?? "use") {
  const ts = prelude + `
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
  if (typeof v === "boolean") return "b(" + v + ")";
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
  if (props !== null && Object.keys(props).some(k => k !== "value" && k !== "xml:lang" && k !== "active")) {
    throw Error("Unexpected attribute");
  }
  const field = k => Object.hasOwn(props, k) ? item(props[k]) : "-";
  const object = props === null ? "null" : "{" + field("value") + "," + field("xml:lang") + "," + field("active") + "}";
  const name = typeof tag === "function" ? tag.name : tag;
  events.push(name + object + "[" + children.map(item).join(",") + "]=" + answer);
  return answer;
}
`;

// These fixtures have string literals and balanced expressions only.
// Wrap a whole initializer, including every nested h(...) call. Skip
// quoted commas and braces so probes cannot change the argument list.
function quotedEnd(js, at) {
  const quote = js[at];
  for (let i = at + 1; i < js.length; i++) {
    if (js[i] === "\\") i++;
    else if (js[i] === quote) return i + 1;
  }
  throw Error("Unclosed literal in compiled JSX");
}

function initializerEnd(js, start) {
  let depth = 0;
  for (let i = start; i < js.length; i++) {
    const c = js[i];
    if (c === '"' || c === "'") i = quotedEnd(js, i) - 1;
    else if (depth === 0 && (c === "," || c === "}")) return i;
    else if ("([{".includes(c)) depth++;
    else if (")]}".includes(c)) depth--;
  }
  throw Error("Unclosed property initializer");
}

function tapFields(js) {
  const marker = /(value|active|"xml:lang"):\s+/y;
  let out = "";
  for (let i = 0; i < js.length;) {
    marker.lastIndex = i;
    const match = marker.exec(js);
    if (match) {
      const start = marker.lastIndex;
      const end = initializerEnd(js, start);
      const key = match[1] === '"xml:lang"' ? match[1] : JSON.stringify(match[1]);
      out += match[0] + "tap(" + key + ", " + tapFields(js.slice(start, end)) + ")";
      i = end;
    } else if (js[i] === '"' || js[i] === "'") {
      const next = quotedEnd(js, i);
      out += js.slice(i, next);
      i = next;
    } else {
      out += js[i++];
    }
  }
  return out;
}

export function instrument(js) {
  const where = js.indexOf("export function ");
  if (where < 0) throw Error("Expected an exported renderer");
  const prelude = js.slice(0, where).replace("function h(", "function original(")
    .replace(/function (Score|Shift)\(props\) \{\s*return ([^;]+);\s*}/g, (_, name, body) =>
      `function ${name}(props) {
        if (arguments.length !== 1 || Reflect.ownKeys(props).join() !== "value") throw Error("Component argument");
        const answer = ${tapFields(body)};
        events.push("call:${name}(" + props.value + ")=" + answer);
        return answer;
      }`);
  return observer + prelude + tapFields(js.slice(where));
}
