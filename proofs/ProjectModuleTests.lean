import ProjectModule
/- Inspect proposed import boundaries directly in the kernel. These tests
   do not depend on the compiler rejecting bad syntax before it reaches
   the independent reader. -/
namespace ProjectModuleTests
open Source Source.Project

private def moduleWith (pre : String)
    (body : String := "export function id(x: bigint): bigint {return x;}
      function id_ensures(x: bigint,r: bigint): boolean {return x === r;}") : Module :=
  ⟨letters "main", letters (pre ++ body), (letters pre).length⟩

private def qualified := moduleWith "import/*☃*/{a,b,}from './lib-1.js';\nimport {where} from \"./_0.js\";"
example : qualified.Valid := by decide +kernel
example : qualified.imports = some [
    ⟨letters "lib-1",[letters "a",letters "b"]⟩, ⟨letters "_0",[letters "where"]⟩] := by decide +kernel
example : qualified.exports = [letters "id"] := by decide +kernel
example : (moduleWith "").Valid := by decide +kernel
example : (moduleWith "import {type} from './types.js';").Valid := by decide +kernel
example : (moduleWith "import {\\u0066oo} from './a.js';").imports =
    some [⟨letters "a",[letters "foo"]⟩] := by decide +kernel
example : (moduleWith "import {sub} from './a.js';"
    "export type A = bigint; export const id = (x: A): A => sub(x);
     function id_ensures(x: A, r: A): boolean {return x === r;}").Valid := by decide +kernel
example : (moduleWith "" "export function isBig(x:bigint|null):x is bigint{return x!==null;}").Valid := by
  decide +kernel
-- An implementation and its contract must already pair locally.
example : ¬ (moduleWith "" "function f(x:bigint): bigint{return x;}").Valid := by decide +kernel
example : ¬ (moduleWith "" "function f_ensures(x:bigint,r:bigint):boolean{return true;}").Valid := by
  decide +kernel
example : ¬ (moduleWith "" "type X = bigint;").Valid := by decide +kernel
example : ¬ (moduleWith "" "").Valid := by decide +kernel
example : ¬ (moduleWith "" "import {x} from './dep.js';").Valid := by decide +kernel
-- A forged cut cannot expose code hidden in a line comment, even if it
-- ends in ';'. Also reject an incorrect cut when the rest starts with
-- a newline and the resulting declaration list would be unchanged.
example : ¬ (moduleWith "import {x} from './d.js'; //;" "\nexport function isBig(x: bigint): x is bigint {return true;}").Valid := by
  decide +kernel
example : ¬ (moduleWith "import {x} from './d.js'; /*;" "*/export function isBig(x: bigint): x is bigint {return true;}").Valid := by
  decide +kernel
example : (moduleWith "import {x} from './d.js' /*;*/;" "\nexport function isBig(x: bigint): x is bigint {return true;}").Valid := by
  decide +kernel
example : ¬ (moduleWith "import {x} from './d.js'; //;").Valid := by decide +kernel
example : ¬ (moduleWith "import {x} from './d.js';" "#! a hidden line\nfunction ignored(){}").Valid := by
  decide +kernel
example : ¬ ({qualified with name := letters "../lib"}).Valid := by decide +kernel
example : ¬ ({qualified with offset := qualified.offset-1}).Valid := by decide +kernel
example : ¬ ({qualified with offset := 0}).Valid := by decide +kernel
example : ¬ ({qualified with offset := 9999}).Valid := by decide +kernel
-- The local value names, type aliases and imported names must be disjoint.
example : ¬ (moduleWith "import {id} from './a.js';").Valid := by decide +kernel
example : ¬ (moduleWith "import {e,e} from './a.js';").Valid := by decide +kernel
example : ¬ (moduleWith "import {e} from './a.js';import {e} from './b.js';").Valid := by decide +kernel
example : ¬ (moduleWith "import {A} from './a.js';" "type A = bigint;
   function isBig(x:bigint|null):x is bigint{return x!==null;}").Valid := by decide +kernel
-- Restrict the grammar to direct named bindings from sibling modules.
example : ¬ (moduleWith "import type {A} from './a.js';").Valid := by decide +kernel
example : ¬ (moduleWith "import {type A} from './a.js';").Valid := by decide +kernel
example : ¬ (moduleWith "import {f as g} from './a.js';").Valid := by decide +kernel
example : ¬ (moduleWith "import {f} from './a.js'; run();").Valid := by decide +kernel
example : ¬ (moduleWith "export {f} from './a.js';").Valid := by decide +kernel
example : ¬ (moduleWith "import x from './a.js';").Valid := by decide +kernel
example : ¬ (moduleWith "import * as x from './a.js';").Valid := by decide +kernel
example : ¬ (moduleWith "import {} from './a.js';").Valid := by decide +kernel
example : ¬ (moduleWith "import './a.js';").Valid := by decide +kernel
example : ¬ (moduleWith "import {f} from './a.js'").Valid := by decide +kernel
example : ¬ (moduleWith "import {f} from './a.ts';").Valid := by decide +kernel
example : ¬ (moduleWith "import {f} from 'a';").Valid := by decide +kernel
example : ¬ (moduleWith "import {f} from './a.js' with {type:'json'};").Valid := by decide +kernel
example : ¬ (moduleWith "import {f} from '../a.js';").Valid := by decide +kernel
example : ¬ (moduleWith "import {f} from './-x.js';").Valid := by decide +kernel
example : ¬ (moduleWith "import {f} from './.js';").Valid := by decide +kernel
example : ¬ (moduleWith "import {f} from './a/b.js';").Valid := by decide +kernel
example : ¬ (moduleWith "import {f} from './\\u0061.js';").Valid := by decide +kernel
example : ¬ (moduleWith "import {f} from './a.JS';").Valid := by decide +kernel
example : ¬ (moduleWith "import {f} from './α.js';").Valid := by decide +kernel
example : ¬ (moduleWith "import {3} from './a.js';").Valid := by decide +kernel

private def use (s : String) : Module :=
  moduleWith "import * as prices from './lib.js';"
    ("export function receipt(x:bigint):bigint{return " ++ s ++
      ";} function receipt_ensures(x:bigint,r:bigint):boolean{return r===x;}")

example : (use "prices.tax(prices.net(prices.tax(x)))").imports =
    some [⟨letters "lib",[letters "tax",letters "net"]⟩] := by decide +kernel
example : (use "prices.tax(x)").Valid := by decide +kernel
example : (use "prices.tax(x)").body = (use "tax(x)").rawBody := by decide +kernel
example : (use "other.prices.tax(x)").imports = none := by decide +kernel
example : (use "prices.tax(x) + tax(x)").imports = none := by decide +kernel
example : (use "prices.tax.call(null,x)").imports = none := by decide +kernel
example : (use "prices['tax'](x)").imports = none := by decide +kernel
example : (use "prices.tax(x) + prices.tax").imports = none := by decide +kernel
example : (use "prices.x(x)").imports = none := by decide +kernel
example : (use "prices.tax(x) + 'prices.tax'").imports = none := by decide +kernel
example : (use "prices.tax(x) + 'unrelated'").imports =
    some [⟨letters "lib",[letters "tax"]⟩] := by decide +kernel

end ProjectModuleTests
