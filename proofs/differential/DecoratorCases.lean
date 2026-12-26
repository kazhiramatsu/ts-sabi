import DecoratorLaws

namespace DecoratorCases
open ECMA.Decorators ECMA.Objects

private def samples : List Int :=
  [-340282366920938463463374607431768211457,-5,-2,0,1,3,5,340282366920938463463374607431768211457]

private def text (units : ECMA.Ident) := String.ofList (units.map Char.ofNat)

private def observe (tag : String) (next : Step → Int → Int) :
    Pipeline → Int → List String
  | [],_ => []
  | d :: ds,v => s!"{tag}{text d.name}({v})" :: observe tag next ds (next d v)

private def values (x : Int) (tag : String) (ds : Pipeline) (v : Int) :=
  observe tag (fun d n => d.expr.eval (scope x vName n)) ds v

private def read (p : Plan) (x slot : Int) :=
  let next := fun (d : Step) (n : Int) => n + d.expr.eval (scope x xName x)
  observe "G" next p.get slot ++ observe "M" next p.method (adjust x p.get slot)

private def extras (ds : Pipeline) := ds.map fun d => "E" ++ text d.name

private def trace (p : Plan) (x : Int) :=
  (p.calls.map fun name => "D" ++ text name) ++ extras p.classExtra ++ extras p.methodExtra ++
  values x "I" p.init x ++ extras p.accessorExtra ++ read p x (p.initial x) ++
  values x "S" p.set (p.read x (p.initial x)) ++ read p x (p.assigned x)

private def describe (f : File) (x : Int) : Option String := do
  let p ← f.program.build
  let out ← runFile (some f) f.name x
  let .ok (.prim (.big value)) := out.result | none
  let some (.field (.prim (.big written))) :=
    privateFind out.heap Model.instanceId Model.slot | none
  _root_.guard (written == p.assigned x && value == f.output x)
  let some ⟨.accessor (some get) (some set),false,true⟩ :=
    (out.heap Model.box.prototype).own Model.amountKey | none
  _root_.guard (get == Model.getterId && set == Model.setterId)
  let events := String.intercalate "/" (trace p x)
  return s!"{value} {f.judge x} {events}"

-- Diagnostic only. This is not the verified source semantics. Older
-- transforms can run accessor extras as instance method extras and
-- reverse stacked init functions. Predict each exact trace instead of
-- ignoring the affected cases or tolerating arbitrary output changes.
private def alternate (f : File) (x : Int) (early reverse : Bool) : Option String := do
  let original ← f.program.build
  let p := {original with
    methodExtra := if early then original.methodExtra ++ original.accessorExtra
                   else original.methodExtra
    accessorExtra := if early then [] else original.accessorExtra
    init := if reverse then original.init.reverse else original.init }
  let out ← p.perform x Model.installed
  let .ok (.prim (.big value)) := out.result | none
  let accepted := f.post.eval (f.args x value)
  let events := String.intercalate "/" (trace p x)
  return s!"{value} {accepted} {events}"

def cases (files : List String) (diagnose : Bool) : IO Unit := do
  for (stem,i) in files.zipIdx do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".js"))
    let some f := readPair ts js | throw (IO.userError ("unsupported pair " ++ stem))
    for x in samples do
      let some row := describe f x | throw (IO.userError ("unrecognized observation " ++ stem))
      IO.println s!"{i} {x} {row}"
      if diagnose then
        for (a,b) in [(true,false),(false,true),(true,true)] do
          let some variant := alternate f x a b | throw (IO.userError ("missing variant " ++ stem))
          IO.println s!"{i} {x} {variant}"

end DecoratorCases

def main (args : List String) : IO Unit :=
  if args.head? == some "--diagnose" then DecoratorCases.cases (args.drop 1) true
  else DecoratorCases.cases args false
