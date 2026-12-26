import UMDProgram

/- Read the declarations, implementation and compiler output independently.
   Observe the emitted script with each combination of host bindings. -/
namespace UmdCases
open ECMA ECMA.UMD

private def display (name : Ident) := String.ofList (name.map Char.ofNat)

private def modules : List (ModuleBinding × String) :=
  [(.absent, "absent"), (.null, "null"), (.object, "object"), (.other, "other")]

private def loaders : List (DefineBinding × String) :=
  [(.absent, "absent"), (.other, "other"), (.callable false, "unmarked"), (.callable true, "amd")]

private def inputs : List Int := [-(2^170), -5, -1, 0, 1, 3, 17, 2^170]

private def label : Route → String
  | .commonJS => "common"
  | .amd => "amd"
  | .global => "global"

private def trace (events : List UMD.Event) :=
  String.intercalate "," <| events.map fun
    | .construct _ => "construct"
    | .writeExports _ => "exports"
    | .register => "register"
    | .writeGlobal _ _ => "global"

private def line (fields : List String) : IO Unit :=
  IO.println (String.intercalate " " fields)

private def keys (api : Factory) : IO String := do
  let methods ← api.keys.mapM fun key => do
    let some fn := api.get key | throw (IO.userError "No exported method")
    return display key ++ "/" ++ toString fn.params.length
  return String.intercalate "," methods

private def invoke (name : String) (api : Factory) (q : Namespaces.Task) : IO Unit := do
  let visible := api.get q.entry.qualified
  let exposed := visible.isSome
  let body := visible.getD q.body
  let run := fun fn args => Namespaces.run Namespaces.concrete api.table Namespaces.stepLimit
    (Namespaces.start q.entry.scope fn args)
  let n := q.body.params.length
  for x in (if n == 0 then [0] else inputs) do
    let args := (List.range n).map fun i => x + Int.ofNat i * (x - 1)
    let some result := run body args | throw (IO.userError "Implementation did not return")
    let some expected := run q.post args | throw (IO.userError "Specification did not return")
    unless result == q.actual.value args && expected == q.expected.value args do
      throw (IO.userError "Concrete and symbolic evaluations disagree")
    let argText := if args.isEmpty then "_" else String.intercalate "," (args.map toString)
    line [name, display q.entry.qualified, toString exposed, argText, toString result,
      toString (result == expected)]

private def observe (name : String) (f : UMD.File) (p : UMD.Program) : IO Unit := do
  let verdicts := f.tasks.map fun q =>
    display q.entry.qualified ++ "=" ++ toString q.failure.isNone
  line [name, display p.alias, String.intercalate "," verdicts]
  let prior : Factory := ⟨[], []⟩
  let old : Library := ⟨0, prior⟩
  for (modKind, modLabel) in modules do
    for (loader, loaderLabel) in loaders do
      let h : Host := {
        moduleBinding := modKind, defineBinding := loader, next := 1
        exports := some old, globals := fun _ => some old, registry := [prior] }
      let delivered := p.load h
      let some api := delivered.receive f.surface.alias | throw (IO.userError "No library")
      let (resolved, later) ← match delivered.route with
        | .amd => do
          let some (fresh, next, events) := delivered.host.instantiate
            | throw (IO.userError "Missing registration")
          unless fresh == api && delivered.host.next == h.next do
            throw (IO.userError "Invalid lazy publication")
          pure (next, events)
        | _ => pure (delivered.host, [])
      unless api.serial == h.next && api.factory == p.factory &&
          resolved.next == h.next + 1 && resolved.registry == h.registry &&
          resolved.globals [] == h.globals [] &&
          (delivered.route == .commonJS || resolved.exports == h.exports) &&
          (delivered.route == .global || resolved.globals p.alias == h.globals p.alias) do
        throw (IO.userError "Loader modified unrelated state")
      line [name, modLabel, loaderLabel, label delivered.route,
        trace delivered.events, trace (delivered.events ++ later), ← keys api.factory]
      for q in f.tasks do invoke name api.factory q

def run (paths : List String) : IO Unit := do
  for path in paths do
    let decl := Source.letters (← IO.FS.readFile (path ++ ".d.ts"))
    let ts := Source.letters (← IO.FS.readFile (path ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (path ++ ".js"))
    let some f := readTriple decl ts js | throw (IO.userError ("Unmatched UMD " ++ path))
    let some p := Reader.emitted js | throw (IO.userError ("Unread output " ++ path))
    let some name := (System.FilePath.mk path).fileName | throw (IO.userError "No file name")
    observe name f p

end UmdCases

def main := UmdCases.run
