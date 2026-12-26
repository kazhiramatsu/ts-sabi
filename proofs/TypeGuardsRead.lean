import TypeGuards
import AssertionsRead

/- Complete list of named unary exported TypeScript functions. The
   assertion reader supplies the restricted lexer, primitive type parser
   and ASI checks. It deliberately refuses comments and escaped bindings.
   The body language has no calls into another declaration. -/
namespace ECMA.TypeGuards
open Source
open ECMA.Assertions (Input)

namespace Reader

def binding (name : List Nat) : Bool :=
  Template.strictBinding name &&
    !["Object","Number","NaN","Infinity"].any fun s => name == letters s

private def zero : List Item → Option Bool
  | [.word [48]] => some false
  | [.punct 45,.word [48]] => some true
  | _ => none

private def literal : List Item → Option Literal
  | [.quoted []] => some .emptyText
  | [.word [48,110]] | [.punct 45,.word [48,110]] => some .zeroBig
  | [.word w] =>
    if w == letters "true" then some (.flag true)
    else if w == letters "false" then some (.flag false)
    else if w == [48] then some .zeroNumber else none
  | [.punct 45,.word [48]] => some .zeroNumber
  | _ => none

def ty : Nat → List Item → Option Ty
  | 0,_ => none
  | fuel+1,raw =>
    let atom : List Item → Option Ty := fun items =>
      match items with
      | [.group 40 inner] => ty fuel inner
      | [.group 123 []] => some .present
      | _ => (Assertions.Reader.domain 1 items).map Ty.base <|> (literal items).map Ty.literal
    let both := fun terms => chain (Item.atCode 38) atom Ty.inter terms
    chain (Item.atCode 124) both Ty.union raw

private def parameter (input : List Nat) : List Item → Bool
  | [.word id] => id == input
  | _ => false

private def zeroPair (name : List Nat) (a b : List Item) : Option Bool := do
  _root_.guard (parameter name a)
  zero b

private def call (input : List Nat) (fuel : Nat) : List Item → Option Probe
  | [.word cls,.punct 46,.word op,.group 40 args] => do
    if cls == letters "Number" then
      _root_.guard (parameter input (stripParens fuel args))
      if op == letters "isNaN" then return .nan
      _root_.guard (op == letters "isFinite")
      return .finite
    _root_.guard (cls == letters "Object" && op == letters "is")
    let [xs,ys] := args.splitOnP (Item.atCode 44) | none
    let a := stripParens fuel xs
    let b := stripParens fuel ys
    let negative ← zeroPair input a b <|> zeroPair input b a
    return if negative then .negativeZero else .positiveZero
  | _ => none

private def equality : Item → Bool
  | .equal .. => true
  | _ => false

private def compareTo (name : List Nat) (a b : List Item) : Option Probe := do
  _root_.guard (parameter name a)
  if parameter name b then return .self
  return .literal (← literal b)

private def comparison (input : List Nat) (fuel : Nat) (terms : List Item) : Option Expr := do
  let (xs,.equal true positive :: ys) := terms.span (fun i => !equality i) | none
  let a := stripParens fuel xs
  let b := stripParens fuel ys
  let p ← compareTo input a b <|> compareTo input b a
  return if positive then .probe p else .neg (.probe p)

-- Only null/undefined tests may use loose equality. Source.readExpr
-- supplies those tests and the strict typeof comparisons.
def expression (input : List Nat) : Nat → List Item → Option Expr
  | 0,_ => none
  | fuel+1,raw =>
    let atom : List Item → Option Expr := fun part =>
      match part with
      | [.group 40 inner] => expression input fuel inner
      | .punct 33 :: tail => do
        _root_.guard (!tail.any equality)
        return .neg (← expression input fuel tail)
      | other =>
        if parameter input other then some .input else
          (call input fuel other).map Expr.probe <|>
            comparison input fuel other <|>
            (readExpr input true fuel other).map Expr.primitive
    let both := chain (fun i => match i with | .andOp => true | _ => false) atom Expr.both
    chain (fun i => match i with | .orOp => true | _ => false) both Expr.either raw

private def returned (input : List Nat) (fuel : Nat) (raw : List Item) :
    Option (Body × List Item) := do
  let .word kw :: terms := raw | none
  _root_.guard (kw == letters "return")
  let (expr,tail) := terms.span (fun i => !i.atCode 59)
  return (.output (← expression input fuel expr),tail.tail)

private def arm (input : List Nat) (fuel : Nat) : List Item → Option (Body × List Item)
  | .group 123 inner :: tail => do
    let (b,[]) ← returned input fuel inner | none
    return (b,tail)
  | other => returned input fuel other

def body (input : List Nat) (fuel : Nat) : Nat → List Item → Option Body
  | 0,_ => none
  | left+1,raw => do
    if let .word kw :: .group 40 condition :: rest := raw then
      if kw == letters "if" then
        let c ← expression input fuel condition
        let (yes,tail) ← arm input fuel rest
        let after := if tail.head?.any (Item.named "else") then tail.tail else tail
        let next := match after with
          | [.group 123 inner] => inner
          | _ => after
        return .branch c yes (← body input fuel left next)
    let (b,[]) ← returned input fuel raw | none
    return b

-- An empty pair of braces in a predicate is a type token. Function
-- bodies must be nonempty, consume every statement and return a Boolean.
private def signatureToken : Item → Bool
  | .group 123 (_ :: _) => false
  | _ => true

def function (fuel : Nat) (raw : List Item) : Option (Function × List Item) := do
  let .word pub :: .word kw :: .word name ::
      .group 40 (.word input :: .punct 58 :: arg) ::
      .punct 58 :: .word subject :: .word isKw :: rest := raw | none
  _root_.guard (pub == letters "export" && kw == letters "function" && binding name &&
    binding input && subject == input && isKw == letters "is")
  let (result,.group 123 code :: tail) := rest.span signatureToken | none
  let argument ← ty fuel arg
  let target ← ty fuel result
  let b ← body input fuel (code.length + 1) code
  if safe : b.booleanResult = true then
    if subset : target.subset argument = true then
      return (⟨name,input,argument,target,b,safe,subset⟩,tail)
  none

def functions (fuel : Nat) : Nat → List Item → Option (List Function)
  | _,[] => some []
  | 0,_ => none
  | left+1,raw => do
    let (fn,tail) ← function fuel raw
    return fn :: (← functions fuel left tail)

def source (text : List Nat) : Option File := do
  let raw ← Assertions.Reader.items text
  return ⟨← functions text.length (raw.length + 1) raw⟩

end Reader

def accepted (f : File) := !f.functions.isEmpty && decide f.names.Nodup
def readTS (text : List Nat) := (Reader.source text).filter accepted
def typeCheck (text : List Nat) := (readTS text).any File.verify

def Parsed (ts : List Nat) (f : File) :=
  Reader.source ts = some f ∧ accepted f = true

def TypeCorrect (ts : List Nat) := ∃ f, Parsed ts f ∧ f.Valid

def TypeCorrectAt (ts : List Nat) (f : File) (i : Nat) :=
  Parsed ts f ∧ ∃ fn, f.functions[i]? = some fn ∧ f.names[i]? = some fn.name ∧ fn.Valid

def TypeCounterexampleAt (ts : List Nat) (f : File) (i : Nat) (w : Witness) :=
  Parsed ts f ∧ ∃ fn, f.functions[i]? = some fn ∧ f.names[i]? = some fn.name ∧
    fn.Reproduces w

def invoke (f : File) (name : List Nat) (v : Input) :=
  (f.functions.find? fun fn => fn.name == name).map fun fn => fn.execute v

variable {ts : List Nat} {f g : File} {i : Nat} {w : Witness} {fn : Function}

theorem readTS_iff : readTS ts = some f ↔ Parsed ts f := Option.filter_eq_some_iff

theorem Parsed.same (src : Parsed ts f) (other : Parsed ts g) : f = g :=
  Option.some.inj (src.1.symm.trans other.1)

theorem Parsed.distinct (src : Parsed ts f) : f.names.Nodup :=
  of_decide_eq_true ((Bool.and_eq_true ..).mp src.2).2

theorem Parsed.nonempty (src : Parsed ts f) : f.functions ≠ [] := by
  have yes := src.2
  simp [accepted] at yes
  exact yes.1

private theorem named {fs : List Function} (distinct : (fs.map Function.name).Nodup)
    (mem : fn ∈ fs) : (fs.find? fun other => other.name == fn.name) = some fn := by
  induction fs with
  | nil => contradiction
  | cons hd tail ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp mem with rfl | inside
    · simp
    · have ne : hd.name ≠ fn.name :=
        fun eq => fresh (List.mem_map.mpr ⟨fn,inside,eq.symm⟩)
      simp [ne,ih rest inside]

theorem Parsed.invoked (src : Parsed ts f) (mem : fn ∈ f.functions) (v : Input) :
    (readTS ts).bind (fun file => invoke file fn.name v) = some (fn.execute v) := by
  simp [readTS_iff.mpr src,invoke,named src.distinct mem]

theorem Parsed.correctAt (src : Parsed ts f) (ok : f.verdicts[i]? = some none) :
    TypeCorrectAt ts f i := by
  obtain ⟨fn,pos,good⟩ := File.verdict_at.mp ok
  exact ⟨src,fn,pos,File.name_at pos,fn.verdict_iff.mp good⟩

theorem Parsed.exposesAt (src : Parsed ts f) (hit : f.verdicts[i]? = some (some w)) :
    TypeCounterexampleAt ts f i w := by
  obtain ⟨fn,pos,bad⟩ := File.verdict_at.mp hit
  exact ⟨src,fn,pos,File.name_at pos,Function.reproduces bad⟩

theorem Parsed.refutedAt (src : Parsed ts f) (hit : f.verdicts[i]? = some (some w)) :
    ¬ TypeCorrectAt ts f i := by
  obtain ⟨_,fn,here,_,bad⟩ := src.exposesAt hit
  rintro ⟨_,other,there,_,valid⟩
  obtain rfl := Option.some.inj (here.symm.trans there)
  exact bad.refutes valid

theorem Parsed.refutedProgram (src : Parsed ts f) (hit : f.verdicts[i]? = some (some w)) :
    ¬ TypeCorrect ts := by
  rintro ⟨file,other,valid⟩
  obtain rfl := src.same other
  obtain ⟨_,fn,pos,_,bad⟩ := src.exposesAt hit
  exact bad.refutes (valid fn (List.mem_of_getElem? pos))

theorem Parsed.allProved (src : Parsed ts f) (ok : f.verdicts.all Option.isNone = true) :
    TypeCorrect ts := ⟨f,src,f.verify_iff.mp ok⟩

theorem type_iff : typeCheck ts = true ↔ TypeCorrect ts := by
  constructor
  · intro ok
    obtain ⟨file,parsed,valid⟩ := (Option.any_eq_true ..).mp ok
    exact (readTS_iff.mp parsed).allProved valid
  · rintro ⟨file,src,valid⟩
    exact (Option.any_eq_true ..).mpr ⟨file,readTS_iff.mpr src,file.verify_iff.mpr valid⟩

theorem TypeCorrectAt.returns (ok : TypeCorrectAt ts f i) (pos : f.functions[i]? = some fn)
    {v : Input} (typed : fn.argument.Accepts v) (b : Bool) :
    (readTS ts).bind (fun file => invoke file fn.name v) = some (boolean b) ↔
      if b then fn.target.Accepts v else ¬fn.target.Accepts v := by
  obtain ⟨src,other,there,_,valid⟩ := ok
  obtain rfl := Option.some.inj (pos.symm.trans there)
  rw [src.invoked (List.mem_of_getElem? pos),Option.some.injEq]
  exact valid.branch typed b

theorem TypeCounterexampleAt.replay (bad : TypeCounterexampleAt ts f i w)
    (pos : f.functions[i]? = some fn) :
    Representable w.value ∧ fn.argument.Accepts w.value ∧
      (readTS ts).bind (fun file => invoke file fn.name w.value) = some (boolean w.actual) ∧
      (w.expected = true ↔ fn.target.Accepts w.value) ∧ w.actual ≠ w.expected := by
  obtain ⟨src,other,there,_,typed,ran,expected,ne⟩ := bad
  obtain rfl := Option.some.inj (pos.symm.trans there)
  exact ⟨w.sample.representable,typed,
    (src.invoked (List.mem_of_getElem? pos) w.value).trans (congrArg some ran),expected,ne⟩

end ECMA.TypeGuards
