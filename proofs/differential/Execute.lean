import EcmaRead
import EcmaEvaluate
import EcmaTermination

/- Input lines are ordinary data, never elaborated as Lean code. -/
namespace Differential
open Primitive ECMA

def valueCode : Value → String
  | .str s => "s:" ++ String.intercalate "," (s.map (toString ∘ UInt16.toNat))
  | .num .nan => "n:nan"
  | .num .negZero => "n:-z"
  | .num (.ord k) => "n:" ++ toString k
  | .big k => "i:" ++ toString k
  | .bool b => "b:" ++ toString b
  | .sym _ => "symbol"
  | .undef => "undef"
  | .null => "null"

def completion : Completion → String
  | .ok v => valueCode v
  | .error .rangeError => "RangeError"
  | .error .typeError => "TypeError"
  | .error .referenceError => "ReferenceError"

def describe : Result → String
  | .outOfFuel => "fuel"
  | .unsupported => "unsupported"
  | .done c => completion c

def outcome (src : String) : String :=
  match read (Source.letters src) with
  | none => "rejected"
  | some p => match findProc p [] (Source.letters "test") with
    | none => "missing"
    | some proc =>
      let machine := describe (run p (cost p proc) (start proc []))
      let composed := ((Eval.eval p p.length proc []).map completion).getD "unsupported"
      if machine == composed then machine else "disagreement " ++ machine ++ " / " ++ composed

end Differential

-- Scalar input keeps literal line terminators in lexical regression cases.
-- Neither mode interprets incoming data as a Lean expression.
def main (args : List String) : IO Unit := do
  if !args.isEmpty && args != ["--scalars"] then throw (IO.userError "Unexpected argument")
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let text := if args.isEmpty then (line.dropSuffix "\n").toString else
      String.ofList ((line.trimAscii.toString.splitOn " ").map fun word =>
        Char.ofNat (word.toNat?.getD 0))
    IO.println (Differential.outcome text)
