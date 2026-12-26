import EffectHeap

/- The body of transfer is
     left.balance -= n;
     right.balance += n;
   The implicit return completes with undefined. These theorems range
   over arbitrary stores and signed BigInts, including negative amounts. -/
namespace ECMA.Effect.Heap.Tests
open Source

def key := letters "balance"
def balance (id : Location) : Ref := ⟨id, key⟩
def amount := letters "n"
def args (n : Int) : Locals := [(amount, .big n)]

def move (left right : Ref) : Block :=
  .compound left .sub (.arg amount)
    (.compound right .add (.arg amount) (.ret .undef))

def transfer (l r : Location) := move (balance l) (balance r)

-- A reader can resolve parameter names once, retaining identity even
-- when two distinct identifiers have the same object as their value.
def byName (env : Receivers) : Option Block := do
  let left ← resolve env (letters "left") key
  let right ← resolve env (letters "right") key
  return move left right

theorem bound {env : Receivers} {l r : Location}
    (left : env.lookup (letters "left") = some l)
    (right : env.lookup (letters "right") = some r) :
    byName env = some (transfer l r) := by
  simp only [byName, resolve, left, right, Option.map_some, Option.bind_eq_bind, Option.bind_some]
  rfl

def debit (h : Memory) (l : Location) (n : Int) :=
  h.replace (balance l) (h.data (balance l) - n)

def moved (h : Memory) (l r : Location) (n : Int) : Outcome :=
  let paid := debit h l n
  let value := paid.data (balance r) + n
  ⟨paid.replace (balance r) value, .ok .undef,
    [(balance l, h.data (balance l) - n), (balance r, value)]⟩

variable {h : Memory} {l r : Location} {out : Outcome}

private theorem argument (s : Memory) (n : Int) :
    Term.eval s (args n) (.arg amount) = some (.ok (.big n)) :=
  eval_arg s List.lookup_cons_self

private theorem subtract (present : balance l ∈ h.own) (n : Int) :
    Term.eval h (args n) (.bin .sub (.read (balance l)) (.arg amount)) =
      some (.ok (.big (h.data (balance l) - n))) := by
  rw [eval_bin, eval_read _ present, argument]
  rfl'

private theorem add (present : balance r ∈ h.own) (n : Int) :
    Term.eval h (args n) (.bin .add (.read (balance r)) (.arg amount)) =
      some (.ok (.big (h.data (balance r) + n))) := by
  rw [eval_bin, eval_read _ present, argument]
  rfl'

theorem transfer_run (left : balance l ∈ h.own) (right : balance r ∈ h.own) (n : Int) :
    run (args n) h (transfer l r) = some (moved h l r n) := by
  have present : balance r ∈ (debit h l n).own := right
  have tail : run (args n) ((debit h l n).replace (balance r)
      ((debit h l n).data (balance r) + n)) (.ret .undef) =
      some (halt _ (.ok .undef)) := run_return (by simp [Term.Supported, Term.reads]) (by rfl')
  have second := run_write present (rhs := .bin .add (.read (balance r)) (.arg amount))
    (by simp [Term.Supported, Term.reads, present]) (add present n) tail
  exact run_write left (by simp [Term.Supported, Term.reads, left]) (subtract left n) second

theorem transfer_exec (left : balance l ∈ h.own) (right : balance r ∈ h.own) (n : Int) :
    Exec h.names (bindings (args n)) h.store (transfer l r).lower (moved h l r n).lower :=
  (run_sound (transfer_run left right n)).exec

-- Reading the right balance after the debit is essential in this case.
-- The original heap is recovered exactly, with both writes still visible.
theorem same_object (present : balance l ∈ h.own) (n : Int) :
    run (args n) h (transfer l l) =
      some ⟨h, .ok .undef, [(balance l, h.data (balance l) - n),
        (balance l, h.data (balance l))]⟩ := by
  rw [transfer_run present present]
  simp only [moved, debit, data_written, Int.sub_add_cancel, write_back]

theorem named_alias {env : Receivers}
    (left : env.lookup (letters "left") = some l)
    (right : env.lookup (letters "right") = some l)
    (present : balance l ∈ h.own) (n : Int) :
    (byName env).bind (run (args n) h) =
      some ⟨h, .ok .undef, [(balance l, h.data (balance l) - n),
        (balance l, h.data (balance l))]⟩ := by
  rw [bound left right]
  exact same_object present n

theorem different_objects (left : balance l ∈ h.own) (right : balance r ∈ h.own)
    (different : l ≠ r) (n : Int) (ran : Runs (args n) h (transfer l r) out) :
    out.result = .ok .undef ∧
      out.writes = [(balance l, h.data (balance l) - n), (balance r, h.data (balance r) + n)] ∧
      out.heap.read (balance l) = some (h.data (balance l) - n) ∧
      out.heap.read (balance r) = some (h.data (balance r) + n) ∧
      out.heap.data (balance l) + out.heap.data (balance r) =
        h.data (balance l) + h.data (balance r) := by
  have apart : balance l ≠ balance r := by simp [balance, different]
  rw [ran.unique (run_sound (transfer_run left right n))]
  simp only [moved, debit, Memory.read, Memory.replace, left, right, apart,
    Ne.symm apart, ↓reduceIte, true_and]
  omega

-- No disjointness premise is needed for preservation of the sum.
theorem conserved (left : balance l ∈ h.own) (right : balance r ∈ h.own)
    (n : Int) (ran : Runs (args n) h (transfer l r) out) :
    out.heap.data (balance l) + out.heap.data (balance r) =
      h.data (balance l) + h.data (balance r) := by
  by_cases same : l = r
  · subst r
    rw [ran.unique (run_sound (same_object left n))]
  · exact (different_objects left right same n ran).2.2.2.2

theorem other_properties {n : Int} (ran : Runs (args n) h (transfer l r) out)
    (p : Ref) (notLeft : p ≠ balance l) (notRight : p ≠ balance r) :
    out.heap.read p = h.read p := by
  apply ran.frame
  simp [transfer, move, Block.compound, Block.targets, notLeft, notRight]

-- The second assignment tries right.balance += n / 0n. No write to
-- the right target occurs, and the earlier debit remains committed.
def badCredit (l r : Location) : Block :=
  .compound (balance l) .sub (.arg amount)
    (.compound (balance r) .add (.bin .div (.arg amount) (.big 0)) (.ret .undef))

private theorem divide_zero (present : balance r ∈ h.own) (n : Int) :
    Term.eval h (args n) (.bin .add (.read (balance r))
      (.bin .div (.arg amount) (.big 0))) = some (.error .rangeError) := by
  rw [eval_bin, eval_read _ present, eval_bin, argument, eval_big]
  rfl'

theorem credit_fails (left : balance l ∈ h.own) (right : balance r ∈ h.own) (n : Int) :
    run (args n) h (badCredit l r) =
      some ⟨debit h l n, .error .rangeError, [(balance l, h.data (balance l) - n)]⟩ := by
  have present : balance r ∈ (debit h l n).own := right
  exact partial_commit left right (by simp [Term.Supported, Term.reads, left])
    (by simp [Term.Supported, Term.reads, Memory.replace, right])
    (subtract left n) (divide_zero present n) (.ret .undef)

theorem missing_target (missing : balance l ∉ h.own) (r : Location) (n : Int) :
    run (args n) h (transfer l r) = none := by
  rw [transfer, move, Block.compound, run]
  simp only [missing, false_and, ↓reduceIte]

-- Distinct addresses with identical initial balances remain distinct.
def exampleHeap : Memory := ⟨[balance 1, balance 2], fun _ => 10⟩

def observe (out : Outcome) :=
  (out.heap.read (balance 1), out.heap.read (balance 2), out.writes, out.result)

theorem separate_example :
    (run (args 3) exampleHeap (transfer 1 2)).map observe =
      some (some 7, some 13, [(balance 1, 7), (balance 2, 13)], .ok .undef) := by rfl'

theorem alias_example :
    (run (args 3) exampleHeap (transfer 1 1)).map observe =
      some (some 10, some 10, [(balance 1, 7), (balance 1, 10)], .ok .undef) := by rfl'

theorem failure_example :
    (run (args 3) exampleHeap (badCredit 1 1)).map observe =
      some (some 7, some 10, [(balance 1, 7)], .error .rangeError) := by rfl'

end ECMA.Effect.Heap.Tests
