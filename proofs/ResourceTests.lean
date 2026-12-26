import ResourceLaws

namespace ECMA.Resources.Tests
open Objects

private def table (a b : Descriptor) : Heap :=
  put (fun _ => {}) 9 {props := [(.sym 0,a),(.sym 1,b)]}

private def getter (p : Ref) : Descriptor := {kind := .accessor (some p) none}
private def data (v : Val) : Descriptor := {kind := .data v true}
private def hooks : Hooks := fun fn self args => do
  if !self.same (.ref 9) || !args.isEmpty then typeError
  else match fn with
    | 20 => ret (.ref 30)
    | 21 => ret (.ref 31)
    | 22 => ret .undef
    | 23 => abrupt (.thrown (.big 99))
    | _ => unsupported
private def d := Proxy.ordinary hooks (fun p => p == 30 || p == 31) 2
private def both := table (getter 20) (getter 21)
private def absent := table (getter 20) (getter 22)
private def failed := table (getter 20) (getter 23)
private def invalid := table (getter 20) (data (.ref 4))
private def nullAsync := table (getter 20) (data (.prim .null))

-- Getter order, captured receiver, callable checks and throw precedence.
example : getMethod symbols d 9 .sync both =
    some ⟨both,.ok (.sync,30),[.call 20 (.ref 9) []]⟩ := by rfl'
example : getMethod symbols d 9 .async both =
    some ⟨both,.ok (.async,31),[.call 21 (.ref 9) []]⟩ := by rfl'
example : getMethod symbols d 9 .async absent =
    some ⟨absent,.ok (.fallback,30),[.call 22 (.ref 9) [],.call 20 (.ref 9) []]⟩ := by rfl'
example : getMethod symbols d 9 .async nullAsync =
    some ⟨nullAsync,.ok (.fallback,30),[.call 20 (.ref 9) []]⟩ := by rfl'
example : getMethod symbols d 9 .async failed =
    some ⟨failed,.error (.thrown (.big 99)),[.call 23 (.ref 9) []]⟩ := by rfl'
example : getMethod symbols d 9 .async invalid =
    some ⟨invalid,.error (.error .typeError),[]⟩ := by rfl'
example : acquire symbols d id .async (.ref 9) [] absent =
    some ⟨absent,.ok [.resource ⟨9,30,.fallback,30⟩],
      [.call 22 (.ref 9) [],.call 20 (.ref 9) []]⟩ := by rfl'
example : acquire symbols d id .sync (.big 4) [] both =
    some ⟨both,.error (.error .typeError),[]⟩ := by rfl'
example : acquire symbols d id .async (.ref 10) [] both =
    some ⟨both,.error (.error .typeError),[]⟩ := by rfl'
example : acquire symbols d id .async (.prim .null) [] both =
    some ⟨both,.ok [.empty],[]⟩ := by rfl'
example : acquire symbols d id .sync .undef [] both = some ⟨both,.ok [],[]⟩ := by rfl'
example : register symbols d id [] [(.sync,.ref 9),(.async,.ref 9),(.sync,.ref 9)] failed =
    some ⟨failed,.ok ⟨[.resource ⟨9,30,.sync,30⟩],some (.thrown (.big 99))⟩,
      [.call 20 (.ref 9) [],.call 23 (.ref 9) []]⟩ := by rfl'

private def a : Abrupt := .thrown (.big 10)
private def b : Abrupt := .thrown (.big 20)
private def c : Abrupt := .thrown (.big 30)
private def handlers : Handlers Nat Nat := {
  sync := fun binding s => (s*10+1,if binding.code == 0 then .ok (.ref 100) else .error a)
  async := fun binding s => (s*10+2,if binding.code == 0 then .thrown b else .settled (some b)) }
private def sync : Entry Nat := .resource ⟨9,30,.sync,1⟩
private def fallback : Entry Nat := .resource ⟨9,30,.fallback,1⟩
private def thrown : Entry Nat := .resource ⟨9,31,.async,0⟩
private def rejected : Entry Nat := .resource ⟨9,31,.async,1⟩
private def ok : Completion Unit := .ok ()
private def leave (stack : Stack Nat) := dispose handlers stack 0 ok

-- A synchronous throw from the async method itself differs from a
-- rejected promise. The fallback always creates a promise.
example : (leave [sync]).events = [.call 9 30 (some a)] := by rfl'
example : (leave [fallback]).events = [.call 9 30 (some a),.wait (some a)] := by rfl'
example : (leave [.resource ⟨9,30,.fallback,0⟩]).events = [.call 9 30 none,.wait none] := by rfl'
example : (leave [thrown]).events = [.call 9 31 (some b)] := by rfl'
example : (leave [rejected]).events = [.call 9 31 (some b),.wait (some b)] := by rfl'
example : (leave [.empty,.empty]).events = [.wait none] := by rfl'
example : (leave [.empty,sync,.empty]).events =
    [.wait none,.call 9 30 (some a),.wait none] := by rfl'
example : (leave [.empty,thrown,sync]).events =
    [.call 9 31 (some b),.wait none,.call 9 30 (some a)] := by rfl'
example : (leave [.empty,rejected,.empty,sync]).events =
    [.call 9 31 (some b),.wait (some b),.call 9 30 (some a)] := by rfl'
example : (leave [rejected,sync]).state = 21 := by rfl'
example : errors (leave [rejected,sync]).out = [a,b] := by rfl'
example : (dispose handlers [rejected,sync] 0 (β := Unit) (.error (.single c))).out =
    .error (.suppressed a (.suppressed b (.single c))) := by rfl'
example : ((Acquired.mk [sync] (some b)).leave handlers 0 (fun _ => (999,ok))).state = 1 := by rfl'
example : errors ((Acquired.mk [sync] (some b)).leave handlers 0 (fun _ => (999,ok))).out =
    [a,b] := by rfl'

private def nested := Reason.suppressed a (.suppressed b (.single c))
private def observed := observe true 40 both 21 (.error nested)

example : observed.answer = .ok 1251 := by rfl'
example : observed.first = 42 := by rfl'
example : (observed.heap 41).own errorKey =
    some ⟨.data (.big 10) true,false,true⟩ := by rfl'
example : (observed.heap 41).own suppressedKey =
    some ⟨.data (.ref 40) true,false,true⟩ := by rfl'
example : (observed.heap 40).own suppressedKey =
    some ⟨.data (.big 30) true,false,true⟩ := by rfl'
example : (observe true 40 both 0 (.error (.suppressed c nested))).answer =
    .error (.thrown (.ref 42)) := by rfl'
example : (observe false 40 both 0 (.error nested)).answer =
    .error (.thrown (.ref 41)) := by rfl'
example : (observe true 40 both 0 (.error (.single c))).answer = .error c := by rfl'

private def world := run {} 42 observed.heap (leave [rejected,fallback]).events observed.answer
example : (world.bind (fun s => s.promises 1)) = some (.fulfilled (.big 1251)) := by rfl'
example : (world.bind (fun s => s.promises 42)) = some (.rejected b) := by rfl'
example : (world.bind (fun s => s.promises 43)) = some (.rejected a) := by rfl'
example : (world.bind (fun s => s.promises 44)) = none := by rfl'
example : (world.map (fun s => s.jobs)) = some [] := by rfl'
example : (world.map (fun s => s.events)) = some [
    .object (.call 31 (.ref 9) []),.settle 42 (.error b),
    .object (.call 30 (.ref 9) []),.settle 43 (.error a),
    .settle 1 (.ok (.big 1251))] := by rfl'
example : (run {} 1 both [.wait none] (.ok 0)) = none := by rfl'

end ECMA.Resources.Tests
