import StatefulCertificate

/- Every update increments a before the division can throw. After a
   RangeError, the next call starts with the new a and the previous b.
   Both names refer to the mutable bindings in state/update.ts. -/
namespace Example.Stateful
open ECMA.Effect ECMA.Effect.Update

def name := Source.letters "update"
def calls (xs : List Int) := xs.map (Call.unary name)

theorem exposed (n : Int) : stateScript.lookup (.unary name n) = some stateTask0.fn := by rfl'

theorem available (q : Call) :
    Available stateScript q ↔ q.name = name ∧ q.args.length = 1 := by
  constructor
  · intro ok
    obtain ⟨d, hd, eq, publicFn, _, arity⟩ := available_iff.mp ok
    have defs : stateScript.decls =
        [stateTask0.fn, stateTask0.post, stateScript.decls[2]'(by decide)] := by rfl'
    rw [defs, List.mem_cons, List.mem_cons, List.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · exact ⟨eq.symm, arity⟩
    all_goals exact False.elim (Bool.noConfusion (show false = true from publicFn))
  · rintro ⟨eq, arity⟩
    exact available_iff.mpr ⟨stateTask0.fn, List.mem_cons_self, eq.symm, rfl, by rfl', arity⟩

theorem reject (s : Store) (q : Call) (hidden : q.name ≠ name ∨ q.args.length ≠ 1)
    (next : ECMA.Completion → Client) :
    runPublic stateScript s (.ask q next) = none := by
  apply denied
  rw [available]
  exact fun h => hidden.elim (· h.1) (· h.2)

def result (n : Int) : ECMA.Completion :=
  if n = 0 then .error .rangeError else .ok (.big (Int.tdiv 1 n))

def changes (count n : Int) : Trace :=
  (a, count + 1) :: (if n = 0 then [] else [(b, Int.tdiv 1 n)])

def effect (s : Store) (n : Int) : Finish :=
  let counted := put s a (s a + 1)
  ⟨if n = 0 then counted else put counted b (Int.tdiv 1 n), result n, changes (s a) n⟩

theorem step (s : Store) (n : Int) :
    Invoked stateScript.names stateTask0.fn s [n] (effect s n) := by
  change Exec [a,b] [(x, .big n)] s body (effect s n)
  by_cases hz : n = 0
  · subst n
    exact zero s
  · simp only [effect, result, changes, hz, ↓reduceIte]
    exact nonzero s n hz

theorem dispatch_update (s : Store) (n : Int) :
    dispatch stateScript s (.unary name n) = some (effect s n) :=
  dispatch_iff.mpr ⟨_, exposed n, step s n⟩

theorem contract (s : Store) (n : Int) :
    Accepted stateScript.names stateTask0 s [n] (effect s n) :=
  state_law0.result (by rfl') (step s n)

def observe (s : Store) := (s a, s b)
def advance (old : Int × Int) (n : Int) :=
  (old.1 + 1, if n = 0 then old.2 else Int.tdiv 1 n)

theorem update_step (s : Store) (n : Int) (out : Finish)
    (h : Invoked stateScript.names stateTask0.fn s [n] out) :
    observe out.store = advance (observe s) n := by
  rw [Exec.unique h (step s n)]
  by_cases hz : n = 0 <;> simp [observe, advance, effect, hz, put, a, b]

def orderedWrites : Int → List Int → Trace
  | _, [] => []
  | count, n :: ns => changes count n ++ orderedWrites (count + 1) ns

theorem batch_log {s final : Store} {es : List Event} {xs : List Int}
    (h : History stateScript s (.batch (calls xs)) es final) :
    es.map (fun e => e.out.result) = xs.map result ∧ writes es = orderedWrites (s a) xs := by
  induction xs generalizing s es with
  | nil =>
    change History stateScript s .done es final at h
    cases h
    exact ⟨rfl, rfl⟩
  | cons n ns ih =>
    simp only [calls, List.map_cons, Client.batch] at h
    cases h with
    | @ask _ _ _ _ _ out head tail =>
      obtain ⟨d, found, run⟩ := head
      obtain rfl := Option.some.inj (found.symm.trans (exposed n))
      have eq : out = effect s n := Exec.unique run (step s n)
      subst out
      obtain ⟨answers, log⟩ := ih tail
      have count : (effect s n).store a = s a + 1 := congrArg Prod.fst (update_step s n _ (step s n))
      rw [count] at log
      exact ⟨congrArg (result n :: ·) answers, congrArg (changes (s a) n ++ ·) log⟩

-- If the whole stream fails there is no new quotient to store.
def latest (old : Int) (xs : List Int) :=
  ((xs.reverse.find? (· != 0)).map (Int.tdiv 1)).getD old

theorem fold_advance (xs : List Int) (i j : Int) :
    xs.foldl advance (i, j) = (i + xs.length, latest j xs) := by
  induction xs generalizing i j with
  | nil => simp [latest]
  | cons n ns ih =>
    simp only [List.foldl_cons, advance, ih, List.length_cons, Int.natCast_succ, Prod.mk.injEq]
    refine ⟨by omega, ?_⟩
    unfold latest
    rw [List.reverse_cons, List.find?_append]
    cases ns.reverse.find? (· != 0) <;> by_cases hz : n = 0 <;> simp [hz]

-- An arbitrary number of successful or failing calls, in both readings.
-- Counts include failures. Only a successful division replaces b.
theorem updates (s : Store) (xs : List Int) :
    ∃ es final, runFile (readTS sourceText) s (.batch (calls xs)) = some (es, final) ∧
      runFile (readJS emittedText) s (.batch (calls xs)) = some (es, final) ∧
      Certified stateScript s (.batch (calls xs)) es final ∧
      es.map Event.call = calls xs ∧ es.map (fun e => e.out.result) = xs.map result ∧
      writes es = orderedWrites (s a) xs ∧ final a = s a + xs.length ∧ final b = latest (s b) xs := by
  obtain ⟨es, final, ran, cert, order, state⟩ :=
    state_correct.updates state_scope s xs exposed observe advance update_step
  obtain ⟨answers, log⟩ := batch_log (xs := xs) cert.history
  unfold observe at state
  rw [fold_advance] at state
  exact ⟨es, final, by rw [state_source]; exact ran, by rw [state_emission]; exact ran,
    cert, order, answers, log, Prod.mk.inj state⟩

-- A fallback call is made exactly when the first call throws.
def retry (n fallback : Int) : Client :=
  .ask (.unary name n) fun
    | .error .rangeError => .ask (.unary name fallback) fun _ => .done
    | _ => .done

theorem retry_ready (n fallback : Int) : Ready stateScript (retry n fallback) := by
  refine .ask ⟨_, exposed n⟩ ?_
  rintro _ (⟨_, rfl⟩ | rfl)
  · exact .done
  · exact .ask ⟨_, exposed fallback⟩ (fun _ _ => .done)

theorem retry_history (s : Store) (n fallback : Int) :
    ∃ es final, runFile (readTS sourceText) s (retry n fallback) = some (es, final) ∧
      runFile (readJS emittedText) s (retry n fallback) = some (es, final) ∧
      Certified stateScript s (retry n fallback) es final ∧
      es.map Event.call = calls (if n = 0 then [n, fallback] else [n]) := by
  obtain ⟨es, final, ts, js, cert, _⟩ := state_clients s (retry_ready n fallback)
  refine ⟨es, final, ts, js, cert, ?_⟩

  have same : runPublic stateScript s (retry n fallback) =
      runPublic stateScript s (.batch (calls (if n = 0 then [n, fallback] else [n]))) := by
    by_cases hz : n = 0
    · subst n
      rfl'
    · simp only [retry, calls, List.map_cons, List.map_nil, Client.batch, runPublic,
        dispatch_update, Option.bind_eq_bind, Option.bind_some, effect, result, hz, ↓reduceIte]
  exact History.batch (runPublic_iff.mp (same.symm.trans (runPublic_iff.mpr cert.history)))

-- The first zero belongs to the attempted prefix. Its write to a survives.
def attempted : List Int → List Int
  | [] => []
  | n :: ns => if n = 0 then [0] else n :: attempted ns

theorem stop_prefix (s : Store) (xs : List Int) :
    runPublic stateScript s (.stopOnError (calls xs)) =
      runPublic stateScript s (.batch (calls (attempted xs))) := by
  induction xs generalizing s with
  | nil => rfl
  | cons n ns ih =>
    by_cases hz : n = 0
    · subst n
      rfl'
    · unfold calls at ih
      simp only [attempted, hz, ↓reduceIte, calls, List.map_cons, Client.stopOnError,
        Client.batch, runPublic, dispatch_update, Option.bind_eq_bind, Option.bind_some, effect, result, ih]

theorem stop_zero (s : Store) (later : List Int) :
    runPublic stateScript s (.stopOnError (calls (0 :: later))) =
      some ([⟨.unary name 0, s, effect s 0⟩], put s a (s a + 1)) := by rfl'

theorem stop_example :
    (runPublic stateScript stateScript.initial (.stopOnError (calls [1,0,-1]))).map
      (fun (es, s) => (writes es, observe s)) = some ([(a,1),(b,1),(a,2)], (2,1)) := by rfl'

theorem continue_example :
    (runPublic stateScript stateScript.initial (.batch (calls [1,0,-1]))).map
      (fun (es, s) => (writes es, observe s)) =
      some ([(a,1),(b,1),(a,2),(a,3),(b,-1)], (3,-1)) := by rfl'

end Example.Stateful
