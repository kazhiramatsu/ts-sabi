import ClosureLaws

namespace ECMA.Closures.ReadTests
open Objects Source
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

private def factoryTS := "function make(base: bigint): (this: bigint,a: bigint,b: bigint) => bigint {
  let total = base;
  return function (this: bigint,a: bigint,b: bigint): bigint {
    total += a; return this + total + b;
  };
}"
private def factoryJS := "function make(base) {
  let total = base;
  return function (a,b) {total += a; return this + total + b;};
}"
private def caller := "const add = make(x); const left = add.bind(2n,3n);
  const first = left.call(5n,4n); const second = add.apply(7n,[8n,9n]); return first + second;"
private def fresh := "const add = make(x); const left = add.bind(2n,3n);
  const first = left.call(5n,4n); const second = make(x).apply(7n,[8n,9n]); return first + second;"
private def claim := "result === 2n * x + 36n"

private def ts (body : String) (post := claim) (factory := factoryTS) :=
  letters (factory ++ "export function use(x: bigint): bigint {" ++ body ++
    "} function use_ensures(x: bigint,result: bigint): boolean {return " ++ post ++ ";}")
private def js (body : String) (post := claim) (factory := factoryJS) :=
  letters (factory ++ "export function use(x) {" ++ body ++
    "} function use_ensures(x,result) {return " ++ post ++ ";}")

private def run (body : String) (x : Int) (factory := factoryJS) :=
  runFile (readJS (js body claim factory)) (letters "use") x

set_option linter.unusedSimpArgs false in
private theorem valid : ProgramCorrect (ts caller) (js caller) := by
  apply verify
  · rfl'
  all_goals
    intros
    simp [Source.letters, Numeral.digit, File.judge, File.output, File.args,
      File.execute, File.accepts, File.enter, Factory.install, Script.run, Term.run,
      Machine.invoke, Machine.make, Machine.call, Lambda.definition, Operator.eval,
      Context.get, Context.eval, Context.args, Context.receiver, Context.locals, Context.update,
      Context.assign, Context.numbers, Context.number, Context.parameters, Context.declare,
      Registry.lookup, Registry.define, Registry.install, Registry.bind,
      Callable.route, Invocation.enter, Invocation.scope, Scope.find, Scope.thisValue,
      Store.add, Store.put, Store.write, Store.read, ECMA.Objects.Val.big, ECMA.Objects.Val.undef,
      ECMA.AsyncFunctions.Condition.eval, ECMA.AsyncFunctions.Comparison.eval,
      ECMA.AsyncFunctions.Arithmetic.names, ECMA.AsyncFunctions.Arithmetic.eval, _root_.guard, Pure.pure, Except.pure, ECMA.Effect.put] <;> grind

example : check (ts caller) (js caller) (-340282366920938463463374607431768211457) =
    some true := program_iff.mp valid _
example : ¬ ProgramCorrect (ts fresh) (js fresh) := by apply failed_at 0; rfl'
example : ∃ f m out, Corresponds (ts fresh) (js fresh) f ∧ Execution (ts fresh) (js fresh) f 0
    (m,out) ∧ f.Violated 0 out := counterexample (by rfl')
example (x : Int) : (run caller x).map (fun s => s.1.trace) =
    some [⟨1,1,.direct,.undef,[.big x]⟩,⟨3,2,.call,.big 2,[.big 3,.big 4]⟩,
      ⟨2,2,.apply,.big 7,[.big 8,.big 9]⟩] := by rfl'
example (x : Int) : (run caller x).map Prod.snd = some (.ok (.big (x*2+36))) := by
  rw [show x*2+36 = 2+(x+3)+4 + (7+(x+3+8)+9) by omega]
  rfl'
example (x : Int) : (run fresh x).map Prod.snd = some (.ok (.big (x*2+33))) := by
  rw [show x*2+33 = 2+(x+3)+4 + (7+(x+8)+9) by omega]
  rfl'

private def arrowTS := "const add=(y: bigint) => y + x; return add(3n);"
private def arrowJS := "const add=(y) => y + x; return add(3n);"
private def add3 := "result === x + 3n"
example (x : Int) : check (ts arrowTS add3 "") (js arrowJS add3 "") x = some true := by
  change some (decide (3+x = x+3)) = some true
  simp [Int.add_comm]
example (x : Int) : (run "const a=(y)=>x+y; x+=3n; return a(7n);" x "").map Prod.snd =
    some (.ok (.big (x+3+7))) := by rfl'
example (x : Int) : (run "const a=(x)=>{x*=3n;return x;};return a(2n)-x;" x "").map Prod.snd =
    some (.ok (.big (2*3-x))) := by rfl'
example (x : Int) : (run "const a=(y)=>{x+=y;return x;};const b=()=>x;return a(2n)+b();" x "").map
    Prod.snd = some (.ok (.big (x+2+(x+2)))) := by rfl'
example (x : Int) : (run "return make(x).bind(8n,2n).bind(7n,5n).call(4n);" x).map Prod.snd =
    some (.ok (.big (8+(x+2)+5))) := by rfl'
example (x : Int) : (run "const a=()=>x;return a.apply(null,[]);" x "").map Prod.snd =
    some (.ok (.big x)) := by rfl'
example (x : Int) : (run "const a=(i)=>x-i;return a.call(undefined,3n);" x "").map Prod.snd =
    some (.ok (.big (x-3))) := by rfl'

private def lexicalTS := "function make(this: bigint,x: bigint): (y: bigint) => bigint {
  return (y: bigint) => this + x + y; }"
private def lexicalJS := "function make(x) {return (y) => this + x + y;}"
private def changed := "function make(x) {return function (y) {return this + x + y;};}"
private def site := "const add=make.call(4n,x);return add.call(20n,3n);"
example (x : Int) : (run site x lexicalJS).map Prod.snd = some (.ok (.big (4+x+3))) := by rfl'
example (x : Int) : (run site x changed).map Prod.snd = some (.ok (.big (20+x+3))) := by rfl'
example : check (ts site "result === x + 7n" lexicalTS) (js site "result === x + 7n" lexicalJS)
    340282366920938463463374607431768211457 = some true := by rfl'
example : readPair (ts site claim lexicalTS) (js site claim changed) = none := by rfl'

private def raiseJS := "const a=(v)=>{x+=v;throw x;};return a(3n)+a(7n);"
private def raiseTS := "const a=(v: bigint): bigint => {x+=v;throw x;};return a(3n)+a(7n);"
example (x : Int) : (run raiseJS x "").map (fun s => (s.1.ctx.get (letters "x"),s.1.trace,s.2)) =
    some (.ok (.big (x+3)),[⟨1,1,.direct,.undef,[.big 3]⟩],.error (.thrown (.big (x+3)))) :=
  by rfl'
example : ¬ ProgramCorrect (ts raiseTS "true" "") (js raiseJS "true" "") :=
  by apply failed_at 1; rfl'
example : run "const a=(v)=>x+v;return a();" 3 "" = none := by rfl'
example : run "return make(x)(1n,2n);" 3 = none := by rfl'
example : (run "return x.call(1n);" 3 "").map Prod.snd = some (.error (.error .typeError)) :=
  by rfl'

-- An erased type, extra declaration, illicit name or body change cannot
-- be supplied by the other text.
example : readPair (ts caller) (js fresh) = none := by rfl'
example : readPair (ts caller) (js caller "true") = none := by rfl'
example : readPair (ts caller) (js caller claim "") = none := by rfl'
example : readPair (ts arrowTS add3 "") (js arrowTS add3 "") = none := by rfl'
example : readPair (ts arrowJS add3 "") (js arrowJS add3 "") = none := by rfl'
example : readJS (js "const a=(x,x)=>x;return a(2n,3n);") = none := by rfl'
example : readJS (js "const a=(this)=>this;return a(x);") = none := by rfl'
example : readJS (js "const a=(v)=>a;return a(x);") = none := by rfl'
example : readJS (js "const a=(v)=>later;const later=x;return a(x);") = none := by rfl'
example : readJS (js "const a=x;const f=()=>{a+=1n;return a;};return f();") = none := by rfl'
example : readJS (js "const make=()=>x;return make();") = none := by rfl'
example : readJS (js "const a=()=>arguments;return a();") = none := by rfl'
example : readJS (js "const a=()=>x;return a.constructor(1n);") = none := by rfl'
example : readJS (js "const a=()=>x;return a.apply(0n,[x,,2n]);") = none := by rfl'
example : readJS (js "const a=()=>x;return a.apply(0n,[...x]);") = none := by rfl'
example : readJS (js "const a=()=>x;return a.apply(0n,x);") = none := by rfl'
example : readJS (js "const a=()=>x;x + = 3n;return a();") = none := by rfl'
example : readJS (js "const a=() = > x; return a();") = none := by rfl'
example : readJS (js "const a=()\n => x; return a();") = none := by rfl'
example : readJS (js "const a=()=>{return\nx;}; return a();") = none := by rfl'
example : readJS (js "const a=()=>{throw\nx;}; return a();") = none := by rfl'
example : readJS (js "const a=()=>x;return a()" ) = none := by rfl'
example : readJS (js "const a=()=>x;return a();" "external") = none := by rfl'
example : readJS (js caller ++ letters "use(0n);") = none := by rfl'

end ECMA.Closures.ReadTests
