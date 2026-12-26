import TypedErasure

namespace TypedErasure.Smoke

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

def parseJS (name text contract : String) : JsProof.Program :=
  match JsProof.frontend name text contract with
  | .ok p => p
  | .error _ => []

def shareTS := include_str "share.mts"
def shareJS := include_str "fixtures/share.mjs"
def shareSpec := include_str "share.spec.json"
def parsedShare := parseJS "share.mjs" shareJS shareSpec
theorem share_pair : Corresponds shareTS parsedShare := by rfl

def badTS := include_str "fixtures/bad/guarded.mts"
def badJS := include_str "fixtures/bad/guarded.mjs"
def badSpec := include_str "fixtures/bad/guarded.spec.json"
def parsedBad := parseJS "guarded.mjs" badJS badSpec
theorem bad_pair : Corresponds badTS parsedBad := by rfl

def fixedTS := include_str "fixtures/fixed/guarded.mts"
def fixedJS := include_str "fixtures/fixed/guarded.mjs"
def parsedFixed := parseJS "guarded.mjs" fixedJS badSpec
theorem fixed_pair : Corresponds fixedTS parsedFixed := by rfl

example : check fixedTS parsedBad = false := by rfl
example : check badTS parsedFixed = false := by rfl

private def runOn (ts name : String) (x : Int) : Option Answer :=
  (read ts).map fun ds => evaluate ds name x

/-- An independent all-input calculation on the parsed TS source, including
    which branch calls the private helper and what argument reaches it. -/
theorem share_all (x : Int) : runOn shareTS "share" x =
    some (if x = 0 then value 0 else
      ⟨.returned (Int.tdiv 84 x), [⟨"unit", [.big x]⟩]⟩) := by
  change some ((value x).bind fun y =>
      if y = 0 then value 0 else (value x).bind fun z =>
        ((value 84).bind fun a => (value z).bind (divide a)).record "unit" z) = _
  by_cases zero : x = 0
  · subst x; rfl
  · simp [Answer.bind, Answer.record, value, divide, zero]

example : runOn shareTS "share" 0 = some ⟨.returned 0, []⟩ := by rfl
example : runOn shareTS "share" (-8) = some ⟨.returned (-10), [⟨"unit", [.big (-8)]⟩]⟩ := by rfl
example : runOn badTS "eager" 0 = some ⟨.rangeError, []⟩ := by rfl
example : runOn fixedTS "eager" 0 = some ⟨.returned 0, []⟩ := by rfl

def badEager := parsedBad[2]'(by decide +kernel)
theorem eager_zero : Counterexample badTS badEager 0 .rangeError := by
  refine ⟨_, rfl, .tail _ (.tail _ (.head _)), ⟨rfl, rfl⟩, rfl, ?_⟩
  change some (JsProof.Completion.ret (.big 0)) ≠ some .rangeError
  intro impossible
  cases impossible

theorem bad_refuted : ¬ Correct badTS parsedBad :=
  eager_zero.refutes (.tail _ (.tail _ (.head _)))

private def unitHeader := "function unit(groups: bigint): bigint"
private def shareLine := "export function share(groups: bigint): bigint { return groups && unit(groups); }"
private def unitLine := unitHeader ++ " { return 84n / groups; }"

example : check (unitLine ++ shareLine) parsedShare = true := by rfl
example : check (unitLine ++ "\r\n" ++ shareLine) parsedShare = true := by rfl
example : check (unitLine ++ "\t" ++ shareLine) parsedShare = true := by rfl

-- A fresh, well-formed TS file may have different declarations or operators.
example : check ("export " ++ unitLine ++ shareLine) parsedShare = false := by rfl
example : check (shareLine ++ unitLine) parsedShare = false := by rfl
example : check (unitLine ++ shareLine ++ shareLine) parsedShare = false := by rfl
example : check (unitLine ++ "export function other(groups: bigint): bigint { return groups && unit(groups); }")
    parsedShare = false := by rfl
example : check (unitLine ++ "export function share(x: bigint): bigint { return x && unit(x); }")
    parsedShare = false := by rfl
example : check (unitHeader ++ "{return 85n/groups;}" ++ shareLine) parsedShare = false := by rfl
example : check (unitHeader ++ "{return 84n&&groups;}" ++ shareLine) parsedShare = false := by rfl
example : check (unitHeader ++ "{return groups/84n;}" ++ shareLine) parsedShare = false := by rfl
example : check (unitHeader ++ "{return 84n/groups;}" ++ shareLine) parsedShare = true := by rfl

-- Closed fragment, strict annotation and lexical boundaries.
private def decl (body : String) := "function f(x:bigint):bigint{" ++ body ++ "}"
example : read (decl "return\nx;") = none := by rfl
example : read (decl "return\rx;") = none := by rfl
example : read (decl "return\r\n (x);") = none := by rfl
example : read (decl "return /*\n*/ x;") = none := by rfl
example : read (decl "return // ignored\r\nx;") = none := by rfl
example : read (decl "return　x;") = none := by rfl
example : read (decl "return1n;") = none := by rfl
example : read (decl "return 1nx;") = none := by rfl
example : read (decl "return 01n;") = none := by rfl
example : read (decl "return 1;") = none := by rfl
example : read (decl "return y;") = none := by rfl
example : read (decl "return x(x);") = none := by rfl
example : read (decl "return f(x);") = none := by rfl
example : read (decl "return g(x);") = none := by rfl
example : read (decl "return x as bigint;") = none := by rfl
example : read (decl "return <bigint>x;") = none := by rfl
example : read (decl "return x!;") = none := by rfl
example : read (decl "return x; x;") = none := by rfl
example : read (decl "return x") = none := by rfl
example : read (decl "return x;" ++ "export {};") = none := by rfl
example : read "function f(x:number):bigint{return 1n;}" = none := by rfl
example : read "function f(x:bigint):number{return x;}" = none := by rfl
example : read "function f(x:bigintX):bigint{return x;}" = none := by rfl
example : read "function f(x:bigint){return x;}" = none := by rfl
example : read "function f(x):bigint{return x;}" = none := by rfl
example : read "functionf(x:bigint):bigint{return x;}" = none := by rfl
example : read "function f(x:bigint,y:bigint):bigint{return x;}" = none := by rfl

-- Division associates to the left. Parentheses change the result.
example : runOn (decl "return 42n/3n/2n;") "f" 0 = some ⟨.returned 7, []⟩ := by rfl
example : runOn (decl "return 42n/(3n/2n);") "f" 0 = some ⟨.returned 42, []⟩ := by rfl
example : runOn (decl "return 0n && 1n/0n;") "f" 0 = some ⟨.returned 0, []⟩ := by rfl
example : runOn (decl "return (0n && 1n)/0n;") "f" 0 = some ⟨.rangeError, []⟩ := by rfl
example : runOn (decl "return (x\n&& 1n)/0n;") "f" 0 = some ⟨.rangeError, []⟩ := by rfl
example : runOn (unitLine ++ decl "return unit(1n/x);") "f" 0 =
    some ⟨.rangeError, []⟩ := by rfl
example : runOn (unitLine ++ decl "return unit(x);") "f" 0 =
    some ⟨.rangeError, [⟨"unit", [.big 0]⟩]⟩ := by rfl

-- A contract declaring boolean inputs cannot be paired with a bigint parameter,
-- even if the otherwise identical JS uses no arithmetic.
def idJS := "export function id(x) { return x; }"
def idTS := "export function id(x: bigint): bigint { return x; }"
def policy (kind : String) :=
  "{\"schema\":\"js-lean.contract/1\",\"module\":\"id.mjs\",\"mode\":\"strict-module\"," ++
  "\"functions\":[{\"name\":\"id\",\"args\":{\"x\":\"" ++ kind ++
  "\"},\"pre\":true,\"post\":{\"return\":\"$x\"}}]}"
example : check idTS (parseJS "id.mjs" idJS (policy "bigint")) = true := by rfl
example : (parseJS "id.mjs" idJS (policy "boolean")).length = 1 := by rfl
example : check idTS (parseJS "id.mjs" idJS (policy "boolean")) = false := by rfl

-- The TS input defines id only. A target drawn from a different module
-- cannot serve as a counterexample, even when its contract would disagree.
theorem absent_target : ¬ Counterexample idTS badEager 7 (.ret (.big 7)) := by
  rintro ⟨decls, parsed, member, _⟩
  have raw : read idTS = some [⟨true, "id", "x", .arg⟩] := by rfl
  cases Option.some.inj (raw.symm.trans parsed)
  rcases List.mem_cons.mp member with wrong | rest
  · have impossible : "eager" = "id" := congrArg Prod.fst wrong
    exact (by decide +kernel : "eager" ≠ "id") impossible
  · cases rest

end TypedErasure.Smoke

#print axioms TypedErasure.Smoke.absent_target

#print axioms TypedErasure.Smoke.share_pair
#print axioms TypedErasure.Smoke.bad_pair
#print axioms TypedErasure.Smoke.fixed_pair
#print axioms TypedErasure.Smoke.share_all
#print axioms TypedErasure.Smoke.eager_zero
#print axioms TypedErasure.Smoke.bad_refuted
