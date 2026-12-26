import DecoratorLaws

namespace ECMA.Decorators.Tests
open Objects

private def ctx : Context Nat := ⟨methodSite,.method,true,[]⟩
private def old : Decorated Nat Nat := ⟨.accessor 1 2,[3],[4],[5]⟩
private def tagged : Host Nat Nat := fun id target context =>
  if context.site.name == classSite.name then
    match target with
    | .classDecl n => .add (some (id+100)) (.finish (.replace (n*10+id)))
    | _ => .finish .invalid
  else .raise (.thrown (.big 27))

example : ctx.add none = .error (.error .typeError) := by rfl'
example : ctx.close.add (some 3) = .error (.error .typeError) := by rfl'
example : ctx.add (some 3) = .ok {ctx with extra := [3]} := by rfl'
example : (Body.add (some 3) (.add (some 4) (.finish .preserve))).respond ctx =
    .ok ({ctx with active := false,extra := [3,4]},.preserve) := by rfl'
example : (Body.add none (.raise (.thrown (.big 5)))).respond ctx =
    .error (.error .typeError) := by rfl'
example : old.update .invalid = .error (.error .typeError) := by rfl'
example : old.update (.replace 7) = .error (.error .typeError) := by rfl'
example : old.update (.accessor none none none) = .ok old := by rfl'
example : old.update (.accessor (some 11) none (some 7)) =
    .ok {old with target := .accessor 11 2,initial := [7,3]} := by rfl'
example : old.update (.accessor none (some 22) none) =
    .ok {old with target := .accessor 1 22} := by rfl'
example : ({old with target := .method 9}).update (.accessor none none none) =
    .error (.error .typeError) := by rfl'
example : ({old with target := .method 9}).update (.replace 10) =
    .ok {old with target := .method 10} := by rfl'
example : ({old with target := .classDecl 9}).update (.accessor none none none) =
    .error (.error .typeError) := by rfl'
example : decorate tagged classSite (.classDecl 0) [1,2,3] =
    .ok ⟨.classDecl 321,[],[103,102,101],[3,2,1]⟩ := by rfl'
example : decorate tagged methodSite (.method 5) [1,2,3] =
    .error (.thrown (.big 27)) := by rfl'
example : decorate tagged classSite (.method 5) [1,2,3] = .error (.error .typeError) := by rfl'
example : decorate (α := Nat) (δ := Nat) (fun id _ _ => .raise (.thrown (.big (Int.ofNat id))))
    methodSite (.method 5) [1,2,3] = .error (.thrown (.big 3)) := by rfl'

private def mark (n : Nat) : Step :=
  ⟨[n],.add (.mul (.var logName) (.big 10)) (.big (Int.ofNat n))⟩
private def m (n : Nat) : Method := ⟨mark n,.big (Int.ofNat n)⟩
private def a : Accessor :=
  ⟨mark 3,.mul (.var vName) (.big 2),.big 3,.add (.var vName) (.big 4)⟩
private def b : Accessor :=
  ⟨mark 6,.add (.var vName) (.big 5),.big 7,.mul (.var vName) (.big 3)⟩
private def source : Program := ⟨[mark 1,mark 4],[m 2,m 5],[a,b]⟩
private def p := source.plan

example : source.build = some p := by rfl'
example : p.calls = [[5],[2],[6],[3],[4],[1]] := by rfl'
example : p.classExtra.map Step.name = [[4],[1]] := by rfl'
example : p.methodExtra.map Step.name = [[5],[2]] := by rfl'
example : p.accessorExtra.map Step.name = [[6],[3]] := by rfl'
example : p.init.map Step.name = [[3],[6]] := by rfl'
example : p.get.map Step.name = [[6],[3]] := by rfl'
example : p.set.map Step.name = [[3],[6]] := by rfl'
example : p.method.map Step.name = [[5],[2]] := by rfl'
example : p.initial 5 = 15 := by rfl'
example : p.read 5 15 = 32 := by rfl'
example : p.assigned 5 = 108 := by rfl'
example : p.log 5 = 415263 := by rfl'
example : p.answer 5 = 415388 := by rfl'
example : p.trace 5 = [
    .call 8 (.ref 2) [],.call 9 (.ref 2) [],
    .call 10 (.ref 4) [],.call 11 (.ref 4) [],
    .call 12 (.ref 4) [.big 5],.call 13 (.ref 4) [.big 10],.privateAdd 4 0,
    .call 14 (.ref 4) [],.call 15 (.ref 4) [],
    .call 5 (.ref 4) [],.call 6 (.ref 4) [],.call 7 (.ref 4) [.big 32],.privateSet 4 0 (.big 108),
    .call 5 (.ref 4) [],.call 6 (.ref 4) []] := by rfl'
example : (p.heap 5 4).own Model.amountKey = none := by rfl'
example : privateFind (p.heap 5) 4 0 = some (.field (.big 108)) := by rfl'
example : (Model.installed 3).own Model.readKey = some ⟨.data (.ref 5) true,false,true⟩ := by rfl'
example : Model.assign p 5 32 Model.empty =
    some ⟨Model.empty,.error (.error .typeError),[.call 7 (.ref 4) [.big 32]]⟩ := by rfl'
example : source.run 5 = some ⟨p.heap 5,.ok (.big 415388),p.trace 5⟩ := by rfl'

end ECMA.Decorators.Tests
