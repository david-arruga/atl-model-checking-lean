import ATLWeakGames.AttractorClosure

/-!
# Starting propagation from seeds

Insert the seed vertices and propagate using the degree array supplied by preparation. The
counter includes queue initialization and seed insertion.
-/
namespace ATLWeakGames.SeededPropagation

open IndexedSolverData (Degrees degree Bounded)
open PropagationMembership AttractorClosure

def seedTimed {n : Nat} (c : WorkQueue.Prices) :
    WorkQueue.Queue n → List (Fin n) → WorkQueue.Queue n × Nat
  | q, [] => (q, 1)
  | q, i :: xs =>
      let r := WorkQueue.requestTimed c q i
      let t := seedTimed c r.1 xs
      (t.1, r.2 + t.2 + 3)

theorem seedTimed_mem {n : Nat} (c : WorkQueue.Prices) (q : WorkQueue.Queue n)
    (xs : List (Fin n)) (i : Fin n) :
    i ∈ (seedTimed c q xs).1.items.toList ↔ i ∈ q.items.toList ∨ i ∈ xs := by
  induction xs generalizing q with
  | nil => simp [seedTimed]
  | cons j xs ih =>
      simp only [seedTimed, ih, WorkQueue.requestTimed_mem, List.mem_cons,
        or_assoc, or_left_comm, or_comm]

theorem seedTimed_done {n : Nat} (c : WorkQueue.Prices) (q : WorkQueue.Queue n)
    (xs : List (Fin n)) : WorkQueue.done (seedTimed c q xs).1 = WorkQueue.done q := by
  induction xs generalizing q with
  | nil => rfl
  | cons j xs ih => simp only [seedTimed, ih, WorkQueue.requestTimed_done]

theorem seedTimed_cursor {n : Nat} (c : WorkQueue.Prices) (q : WorkQueue.Queue n)
    (xs : List (Fin n)) : (seedTimed c q xs).1.cursor = q.cursor := by
  induction xs generalizing q with
  | nil => rfl
  | cons j xs ih => simp only [seedTimed, ih, WorkQueue.requestTimed_cursor]

theorem seedTimed_cost {n : Nat} (c : WorkQueue.Prices) (q : WorkQueue.Queue n)
    (xs : List (Fin n)) :
    (seedTimed c q xs).2 ≤ 1 + (WorkQueue.requestUnit c + 3) * xs.length := by
  induction xs generalizing q with
  | nil => simp [seedTimed]
  | cons j xs ih =>
      have hr := WorkQueue.requestTimed_cost c q j
      have ht := ih (WorkQueue.requestTimed c q j).1
      change (WorkQueue.requestTimed c q j).2 +
        (seedTimed c (WorkQueue.requestTimed c q j).1 xs).2 + 3 ≤ _
      simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

def initialTimed {n : Nat} (c : WorkQueue.Prices) (d : Degrees n) (seeds : List (Fin n)) :
    CounterPropagation.State n × Nat :=
  let q := WorkQueue.emptyTimed c n
  let r := seedTimed c q.1 seeds
  (⟨r.1, d⟩, q.2 + r.2 + 2)

theorem initialTimed_mem {n : Nat} (c : WorkQueue.Prices) (d : Degrees n)
    (seeds : List (Fin n)) (i : Fin n) :
    i ∈ (initialTimed c d seeds).1.queue.items.toList ↔ i ∈ seeds := by
  simp only [initialTimed, seedTimed_mem]
  simp [WorkQueue.emptyTimed]

theorem initialTimed_done {n : Nat} (c : WorkQueue.Prices) (d : Degrees n)
    (seeds : List (Fin n)) : WorkQueue.done (initialTimed c d seeds).1.queue = [] := by
  simp only [initialTimed, seedTimed_done, WorkQueue.emptyTimed_done]

theorem initialTimed_cursor {n : Nat} (c : WorkQueue.Prices) (d : Degrees n)
    (seeds : List (Fin n)) : (initialTimed c d seeds).1.queue.cursor = 0 := by
  simp only [initialTimed, seedTimed_cursor]
  rfl

theorem initialTimed_counts {n : Nat} (c : WorkQueue.Prices) (d : Degrees n)
    (seeds : List (Fin n)) : (initialTimed c d seeds).1.counts = d := rfl

theorem initialTimed_invariant {n : Nat} (c : WorkQueue.Prices) (out : IndexedAdjacency.Rows n)
    (d : Degrees n) (hd : ∀ i, degree d i = (IndexedAdjacency.read out i).length)
    (seeds : List (Fin n)) : CounterPropagation.Invariant out (initialTimed c d seeds).1 := by
  intro i
  simp only [initialTimed_counts, initialTimed_done, List.map_nil, RemainingCounters.remaining_nil]
  exact hd i

theorem initialTimed_settled {n : Nat} (c : WorkQueue.Prices) (out : IndexedAdjacency.Rows n)
    (owner : Fin n → Bool) (player : Bool) (ht : ∀ i, ∃ j, edge out i j)
    (d : Degrees n) (hd : ∀ i, degree d i = (IndexedAdjacency.read out i).length)
    (seeds : List (Fin n)) : Settled out owner player (initialTimed c d seeds).1 := by
  constructor
  · intro i j _ _ hj
    simp [initialTimed_done] at hj
  · intro i hz
    obtain ⟨j, hj⟩ := ht i
    have hpos : 0 < (IndexedAdjacency.read out i).length := List.length_pos_of_mem hj
    rw [initialTimed_counts, hd i] at hz
    omega

theorem initialTimed_cost {n : Nat} (c : WorkQueue.Prices) (d : Degrees n)
    (seeds : List (Fin n)) : (initialTimed c d seeds).2 ≤
      6 + (c.initCell + c.reserveCell) * n + (WorkQueue.requestUnit c + 3) * seeds.length := by
  have h := seedTimed_cost c (WorkQueue.emptyTimed c n).1 seeds
  simp only [initialTimed, WorkQueue.emptyTimed_cost]
  omega

def runTimed {n : Nat} (c : CounterPropagation.Prices) (owner : Fin n → Bool) (player : Bool)
    (pred : IndexedAdjacency.Rows n) (hp : Bounded pred) (d : Degrees n) (seeds : List (Fin n)) :
    CounterPropagation.State n × Nat :=
  let s := initialTimed c.queue d seeds
  let r := CounterPropagation.runTimed c owner player pred hp n s.1
  (r.1, s.2 + r.2 + 1)

theorem runTimed_invariant {n : Nat} (c : CounterPropagation.Prices) (owner :
    Fin n → Bool) (player : Bool)
    (out pred : IndexedAdjacency.Rows n) (hp : Bounded pred)
    (hm : ∀ i j : Fin n, (IndexedAdjacency.read pred j).count i.val =
      (IndexedAdjacency.read out i).count j.val)
    (d : Degrees n) (hd : ∀ i, degree d i = (IndexedAdjacency.read out i).length)
    (seeds : List (Fin n)) : CounterPropagation.Invariant out (runTimed c owner
      player pred hp d seeds).1 :=
  CounterPropagation.runTimed_invariant c owner player out pred hp hm n _
    (initialTimed_invariant c.queue out d hd seeds)

theorem runTimed_exhausted {n : Nat} (c : CounterPropagation.Prices) (owner :
    Fin n → Bool) (player : Bool)
    (pred : IndexedAdjacency.Rows n) (hp : Bounded pred) (d : Degrees n) (seeds : List (Fin n)) :
    (runTimed c owner player pred hp d seeds).1.queue.cursor =
      (runTimed c owner player pred hp d seeds).1.queue.items.size :=
  CounterPropagation.runTimed_exhausted c owner player pred hp n _ (by omega)

theorem runTimed_region_iff {n : Nat} (c : CounterPropagation.Prices) (owner :
    Fin n → Bool) (player : Bool)
    (out pred : IndexedAdjacency.Rows n) (hb : Bounded out) (hp : Bounded pred)
    (hm : ∀ i j : Fin n, (IndexedAdjacency.read pred j).count i.val =
      (IndexedAdjacency.read out i).count j.val) (ht : ∀ i, ∃ j, edge out i j)
    (d : Degrees n) (hd : ∀ i, degree d i = (IndexedAdjacency.read out i).length)
    (seeds : List (Fin n)) (i : Fin n) :
    i ∈ (runTimed c owner player pred hp d seeds).1.queue.items.toList ↔
      Region (edge out) owner player seeds i := by
  exact AttractorClosure.runTimed_region_iff c owner player out pred hb hp hm n
    (initialTimed c.queue d seeds).1
    (initialTimed_invariant c.queue out d hd seeds)
    (initialTimed_settled c.queue out owner player ht d hd seeds) seeds
    (fun j hj => (initialTimed_mem c.queue d seeds j).mpr hj)
    (fun j hj => region_seed (edge out) owner player seeds j ((initialTimed_mem
      c.queue d seeds j).mp hj))
    (by omega) i

theorem runTimed_cost {n : Nat} (c : CounterPropagation.Prices) (owner : Fin n →
    Bool) (player : Bool)
    (pred : IndexedAdjacency.Rows n) (hp : Bounded pred) (d : Degrees n) (seeds : List (Fin n)) :
    (runTimed c owner player pred hp d seeds).2 ≤ WorkQueue.popUnit c.queue + 9 +
      (c.queue.initCell + c.queue.reserveCell + CounterPropagation.vertexUnit c) * n +
      CounterPropagation.arcUnit c * IndexedRowMass.mass pred +
      (WorkQueue.requestUnit c.queue + 3) * seeds.length := by
  have hi := initialTimed_cost c.queue d seeds
  have hr := CounterPropagation.runTimed_cost c owner player pred hp n
    (initialTimed c.queue d seeds).1
  change (initialTimed c.queue d seeds).2 +
    (CounterPropagation.runTimed c owner player pred hp n (initialTimed c.queue
      d seeds).1).2 + 1 ≤ _
  simp only [Nat.add_mul] at *
  omega

def markedTimed {n : Nat} (c : WorkQueue.Prices) (s : CounterPropagation.State n)
    (i : Fin n) : Bool × Nat := (decide (degree s.queue.marks i = 1), c.read + 2)

theorem markedTimed_iff {n : Nat} (c : WorkQueue.Prices) (s : CounterPropagation.State n)
    (i : Fin n) : (markedTimed c s i).1 = true ↔ i ∈ s.queue.items.toList := by
  simpa only [markedTimed, decide_eq_true_eq] using s.queue.marks_ok i

theorem markedTimed_cost {n : Nat} (c : WorkQueue.Prices) (s : CounterPropagation.State n)
    (i : Fin n) : (markedTimed c s i).2 = c.read + 2 := rfl

end ATLWeakGames.SeededPropagation
