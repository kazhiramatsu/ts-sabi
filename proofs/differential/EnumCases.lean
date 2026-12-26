import ObjectEnumRead

namespace EnumCases
open ECMA.Objects ECMA.Objects.Enums

private def inputs : List Int := [-(2^180), -11, -1, 0, 1, 4, 9, 2^180]

private def ascii (s : List UInt16) := String.ofList (s.map (fun c => Char.ofNat c.toNat))

private def entry (k : Key) (v : Val) : IO String := do
  let .str key := k | throw (IO.userError "unexpected symbol key")
  match v with
  | .prim (.str name) => return s!"{ascii key}=s{ascii name}"
  | .prim (.num n) =>
    let some i := n.toBig? | throw (IO.userError "expected integer")
    return s!"{ascii key}=n{i}"
  | _ => throw (IO.userError "unexpected property")

private def event : Event → IO String
  | .define 1 k v => entry k v
  | _ => throw (IO.userError "unexpected write")

private def property (o : Obj) (k : Key) : IO String := do
  let some ⟨.data v true, true, true⟩ := o.own k | throw (IO.userError "unexpected descriptor")
  entry k v

private def evaluate (reading : Option File) (f : File) : IO (List String) := do
  let some out := runFile reading f.name inputs (fun _ => {}) | throw (IO.userError "unsupported")
  let .ok results := out.result | throw (IO.userError "unexpected abrupt completion")
  let obj := out.heap holder
  unless obj.proto == some 0 && obj.extensible do throw (IO.userError "wrong object")
  let log := String.intercalate "|" (← out.events.mapM event)
  let own := String.intercalate "|" (← obj.ownKeys.mapM (property obj))
  unless results == inputs.map (fun x => (f.observe x).result) do throw (IO.userError "mismatch")
  let values := (inputs.zip results).map fun (x, v) => s!"{x} {v} {f.holds ⟨x,v⟩}"
  return [s!"verify {f.verify}", s!"writes {log}", s!"own {own}"] ++ values

def run (stems : List String) : IO Unit := do
  if stems.isEmpty then throw (IO.userError "expected enum modules")
  for stem in stems do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".mjs"))
    let some f := readPair ts js | throw (IO.userError ("unsupported pair " ++ stem))
    let src ← evaluate (readTS ts) f
    let dst ← evaluate (readJS js) f
    unless src == dst do throw (IO.userError "TS/JS mismatch")
    for line in dst do IO.println s!"{stem} {line}"

end EnumCases

def main := EnumCases.run
