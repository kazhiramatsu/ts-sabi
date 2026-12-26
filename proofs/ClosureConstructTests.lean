import ClosureConstructLaws

namespace ECMA.Closures.Construct.Tests
open Objects Source
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

private def code : Builder := ⟨.add (.var [118]) (.var [120]),.sub (.var [118]) (.var [120]),
  .big 5,.alternate (.big 5)⟩
private def ordinary : Builder := {code with site := .ordinary (.big 5)}
private def bound : Builder := {code with site := .bound}
private def explicit : Option Val := some (.ref Model.bound)
private def array := Val.ref Model.array
private def box := Val.ref Model.box
private def boundValue := Val.ref Model.bound
private def table := Model.functions code 3
private def heap := Model.heap code 3

example (x : Int) : Model.raw x code = 5-x := rfl
example (x : Int) : Model.raw x bound = 5+x := rfl
example (x : Int) : Model.raw x ordinary = 5+x := rfl
example (x : Int) : Model.events code x =
    [.call 6 (.ref 2) [],.define 5 Model.key (.big 1),.call 1 (.ref 7) [.big 5],
      .define 7 Model.key (.big (5-x))] := rfl
example (x : Int) : Model.events bound x =
    [.call 1 (.ref 7) [.big 5],.define 7 Model.key (.big (5+x))] := rfl
example (x : Int) : (Model.finalHeap bound x Model.ignored).own Model.key =
    some (Dense.data (.big 0)) := (Model.shape _ _).2.2.1
example (x : Int) : (Model.finalHeap code x Model.fresh).proto = some Model.proto :=
  (Model.shape _ _).1
example : checked table (.prim .null) = none := by rfl'
example : select table box (some .undef) = none := by rfl'
example : reflect table (Model.host 3) 7 box .undef none heap =
    some ⟨heap,.error (.error .typeError),[]⟩ := by rfl'
example : reflect table (Model.host 3) 7 box (.prim .null) none heap =
    some ⟨heap,.error (.error .typeError),[]⟩ := by rfl'
example : constructible (Callable.bound 4 (.direct ⟨3,.arrow,.module,[],()⟩) .undef []) = false :=
  by rfl'

-- length, index 0 and the bound function's prototype all have getters.
private def accessor (i : Ref) : Descriptor := {kind := .accessor (some i) none}
private def argHeap := put heap 3 {
  props := [(Dense.lengthKey,accessor 20),(.index 0,accessor 21)] }
private def hooks (failureAt : Ref) (prototype : Val) : Hooks := fun id _ _ => do
  if id == failureAt then abrupt (.thrown (.big id))
  else if id == 20 then ret (.prim (.num (.ord 0x3ff0000000000000)))
  else if id == 21 then ret (.big 5)
  else if id == 6 then ret prototype
  else unsupported

private def host (failureAt : Ref) (prototype value : Val) : Host Builder :=
  ⟨Model.realm,Proxy.ordinary (hooks failureAt prototype) (fun _ => true) 3,
    fun plan receiver => do
      Model.store receiver (.ofNat plan.newTarget)
      if failureAt == 1 then abrupt (.thrown (.big 1)) else ret value⟩

private def made (parent : Ref) :=
  put (put argHeap 7 {proto := some parent}) 7 {Model.cell 2 with proto := some parent}
private def log : List Objects.Event :=
  [.call 20 (.ref 3) [],.call 21 (.ref 3) [],.call 6 (.ref 2) [],.call 1 (.ref 7) [.big 5],
    .define 7 Model.key (.big 2)]

example : reflect table (host 20 (.ref 10) .undef) 7 box array explicit argHeap =
    some ⟨argHeap,.error (.thrown (.big 20)),[.call 20 (.ref 3) []]⟩ := by rfl'
example : reflect table (host 20 (.ref 10) .undef) 7 box array (some .undef) argHeap =
    some ⟨argHeap,.error (.error .typeError),[]⟩ := by rfl'
example : reflect table (host 20 (.ref 10) .undef) 7 .undef array explicit argHeap =
    some ⟨argHeap,.error (.error .typeError),[]⟩ := by rfl'

section
set_option exponentiation.threshold 2048

example : reflect table (host 21 (.ref 10) .undef) 7 box array explicit argHeap =
    some ⟨argHeap,.error (.thrown (.big 21)),[.call 20 (.ref 3) [],.call 21 (.ref 3) []]⟩ := by rfl'
example : reflect table (host 6 (.ref 10) .undef) 7 box array explicit argHeap =
    some ⟨argHeap,.error (.thrown (.big 6)),log.take 3⟩ := by rfl'
example : reflect table (host 1 (.ref 10) .undef) 7 box array explicit argHeap =
    some ⟨made 10,.error (.thrown (.big 1)),log⟩ := by rfl'
example : reflect table (host 0 (.ref 10) (.big 35)) 7 box array explicit argHeap =
    some ⟨made 10,.ok 7,log⟩ := by rfl'
example : reflect table (host 0 (.ref 10) (.ref 4)) 7 box array explicit argHeap =
    some ⟨made 10,.ok 4,log⟩ := by rfl'
example : reflect table (host 0 (.prim .null) .undef) 7 box array explicit argHeap =
    some ⟨made 8,.ok 7,log⟩ := by rfl'

end

private def body (typed : Bool) (site : String) (other := "v-x") (effect := "hits+=1n;") :=
  let signature := if typed then "this:{value:bigint},v:bigint" else "v"
  "let hits=0n;function Box(" ++ signature ++ "){this.value=new.target===Box?v+x:" ++ other ++
  ";}const Bound=Box.bind({value:0n},5n);Object.defineProperty(Bound,\"prototype\",{get(){" ++
  effect ++ "return Box.prototype;}});const item=Reflect.construct(" ++ site ++
  ");return item.value+hits;"

private def arrow (typed target : Bool) :=
  (if target then "function Box(){}" else "") ++ "const arrow=(v" ++
    (if typed then ":bigint" else "") ++ ")=>v+x;
    const args={get length(){hits+=1n;return 1;},0:x};try{Reflect.construct(" ++
    (if target then "Box,args,arrow" else "arrow,args") ++
    ");return 0n;}catch{return x+hits;}"

private def claim := "result===6n-x"
private def ts (script : String) (post := claim) := letters ("export function use(x:bigint):bigint{" ++
  script ++ "}function use_ensures(x:bigint,result:bigint):boolean{return " ++ post ++ ";}")
private def js (script : String) (post := claim) (name := "use") :=
  letters ("export function " ++ name ++ "(x){" ++ script ++ "}function " ++
    name ++ "_ensures(x,result){return " ++ post ++ ";}")
private def other := "Box,[5n],Bound"
private def badTS := ts (body true other "v+x")
private def badJS := js (body false other "v+x")

set_option linter.unusedSimpArgs false in
private theorem valid : ProgramCorrect (ts (body true other)) (js (body false other)) := by
  apply verify
  · rfl'
  all_goals
    intros
    simp [Source.letters,Numeral.digit,File.judge,File.output,File.args,
      Program.answer, Model.raw, Model.scope, Model.frame, Model.hits, Model.xName, Model.vName,
      ECMA.AsyncFunctions.Arithmetic.eval, ECMA.AsyncFunctions.Condition.eval, ECMA.AsyncFunctions.Comparison.eval, ECMA.Effect.put] <;> grind

example (x : Int) : check (ts (body true other)) (js (body false other)) x = some true :=
  program_iff.mp valid x
example : ¬ ProgramCorrect badTS badJS := by apply failed_at (-2); rfl'
example : check badTS badJS 0 = some true := by rfl'
example : ∃ f, Corresponds badTS badJS f ∧ Execution badTS badJS f (-2) 4 ∧ f.Asserts (-2) 4 false :=
  wrong_result (by rfl') (by rfl')
example : terminal (ts (body true "Bound,[]")) (js (body false "Bound,[]")) 9 = some 14 := by rfl'
example : terminal (ts (body true "Box,[x]")) (js (body false "Box,[x]")) 9 = some 18 := by rfl'
example : terminal (ts (body true "Box,[x*x],Bound")) (js (body false "Box,[x*x],Bound")) (-9) =
    some 91 := by rfl'

private def arrowTS (asTarget : Bool) := ts ("let hits=0n;" ++ arrow true asTarget) "result===x"
private def arrowJS (asTarget : Bool) := js ("let hits=0n;" ++ arrow false asTarget) "result===x"
example : check (arrowTS false) (arrowJS false) (-11) = some true := by rfl'
example : check (arrowTS true) (arrowJS true) 340282366920938463463374607431768211457 =
    some true := by rfl'
example : readPair (arrowTS true) (arrowJS false) = none := by rfl'
example : readPair (ts (body true other)) badJS = none := by rfl'
example : readPair (ts (body true other)) (js (body false "Bound,[]")) = none := by rfl'
example : readJS (js (body false "Box,[v],Bound")) = none := by rfl'
example : readJS (js (body false "Box,[x],Unknown")) = none := by rfl'
example : readJS (js (body false "Box,undefined")) = none := by rfl'
example : readJS (js (body false "Box,[x,2n]")) = none := by rfl'
example : readJS (js (body false other "v-x" "hits+=2n;")) = none := by rfl'
example : readJS (js (body false other "v-x" "hits + =1n;")) = none := by rfl'
example : readJS (js (body false other "v-x" "hits+=1n;throw x;")) = none := by rfl'
example : readJS (js (body false other "outside")) = none := by rfl'
example : readJS (js (body false other) claim "Object") = none := by rfl'
example : readJS (js (body false other) claim "Reflect") = none := by rfl'
example : readJS (js (body false other) "result===hits") = none := by rfl'
example : readJS (js (body false other) ++ letters "use(0n);") = none := by rfl'

end ECMA.Closures.Construct.Tests
