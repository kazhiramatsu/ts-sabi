import NamespaceProjectDirect

namespace ECMA.Namespaces.Project.Direct
open Source

set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

-- The outer call must evaluate both arguments in the client's context,
-- despite the first argument calling back into the required module.
private def modules (typed : Bool) (want : String) : Sources :=
  let math := if typed then
      "function plus(x: bigint, y: bigint): bigint { return x+y; }
       function plus_ensures(x: bigint, y: bigint, r: bigint): boolean { return r===y+x; }
       export = plus;"
    else
      "\"use strict\";
       function plus(x,y) { return x+y; }
       function plus_ensures(x,y,r) { return r===y+x; }
       module.exports = plus;"
  let app := if typed then
      "import Add = require('./math.js');
       function twice(x: bigint): bigint { return Add(x,x); }
       function twice_ensures(x: bigint, r: bigint): boolean { return r===2n*x; }
       function answer(): bigint { return Add(twice(10n),twice(Add(10n,1n))); }
       function answer_ensures(r: bigint): boolean { return r===" ++ want ++ "; }
       export = answer;"
    else
      "\"use strict\";
       const Add = require('./math.js');
       function twice(x) { return Add(x,x); }
       function twice_ensures(x,r) { return r===2n*x; }
       function answer() { return Add(twice(10n),twice(Add(10n,1n))); }
       function answer_ensures(r) { return r===" ++ want ++ "; }
       module.exports = answer;"
  [(letters "math",letters math),(letters "app",letters app)]

private def directAnswer (chunks : List Chunk) : Option Int := do
  let app ← chunks.getLast?
  let answer ← app.image.assigned
  let body ← answer.fn
  execute chunks 100 (.enter ⟨app,answer.scope,body.params,[]⟩ body.body [])

private def observed (f : File) := (f.main,directAnswer f.chunks,f.verdicts)

private theorem positive :
    (readPair (modules true "42n") (modules false "42n")).map observed =
      some (some 42,some 42,[none,none,none]) := by decide +kernel

example : ∃ f, Corresponds (modules true "42n") (modules false "42n") f ∧
    Correct f.chunks ∧ Observed f.chunks entryRoute [] 42 := by
  obtain ⟨f,ok,obs⟩ := Option.map_eq_some_iff.mp positive
  have h := readPair_iff.mp ok
  have proved := h.allProved (congrArg (fun p => p.2.2.all Option.isNone) obs)
  exact ⟨f,h,(program h).mp proved,main_returns h (congrArg Prod.fst obs)⟩

private def fault : Witness := ⟨letters "app.ts.answer",[],42,41⟩

private theorem negative :
    (readPair (modules true "41n") (modules false "41n")).map observed =
      some (some 42,some 42,[none,none,some fault]) := by decide +kernel

example : ∃ f, Corresponds (modules true "41n") (modules false "41n") f ∧
    ¬ Correct f.chunks ∧ ∃ m e, (bodies f.chunks)[2]? = some (m,e) ∧
      Replays f.chunks m e fault ∧ ¬ Fulfills f.chunks m e := by
  obtain ⟨f,ok,obs⟩ := Option.map_eq_some_iff.mp negative
  have h := readPair_iff.mp ok
  have bad : f.verdicts[2]? = some (some fault) := congrArg (fun p => p.2.2[2]?) obs
  obtain ⟨m,e,at_i,_,replayed,failed⟩ := refuted (h.exposesAt bad)
  exact ⟨f,h,fun valid => h.refutedProgram bad ((program h).mpr valid),m,e,at_i,replayed,failed⟩

end ECMA.Namespaces.Project.Direct
