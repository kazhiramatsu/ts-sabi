import JavaScript

namespace RawTemplateCases
open Source

private def samples : List JSText.Units :=
  [[], [0], [0xd800], [0xdc00], [0xd83d,0xde00], [120,92,10], [13,10], [36,123,120,125]]

def run (files : List String) : IO Unit := do
  for (file, i) in files.zipIdx do
    let ts := letters (← IO.FS.readFile (file ++ ".ts"))
    let js := letters (← IO.FS.readFile (file ++ ".js"))
    let some decls := declarationsOf ts | throw (IO.userError "missing function declaration")
    unless JavaScript.bindings js == JavaScript.expectedBindings ts do
      throw (IO.userError "unexpected JavaScript declaration")
    for (input, j) in samples.zipIdx do
      let some (.ok (.str fromSource)) := Scalar.invoke ts decls 0 [.str input]
        | throw (IO.userError ("cannot read TS template " ++ file))
      let some (.ok (.str emitted)) := JavaScript.invoke ts js decls 0 [.str input]
        | throw (IO.userError ("cannot read JS template " ++ file))
      unless fromSource == emitted do throw (IO.userError "template emission mismatch")
      IO.println s!"{i},{j} {emitted.map UInt16.toNat}"

end RawTemplateCases

def main := RawTemplateCases.run
