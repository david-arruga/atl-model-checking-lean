import ATLWeakGames.RelativePropagation
import ATLWeakGames.PropagationAmortized
import ATLWeakGames.SeededPropagation

/-!
# Reusing the propagation state

Each phase inherits the queue, marks and counters left by the preceding phase. The active
subarena is represented implicitly by the unprocessed vertices.
-/
namespace ATLWeakGames.PersistentAttractor

open CounterPropagation PropagationMembership
open IndexedSolverData (degree Bounded)

def active {n : Nat} (s : State n) (i : Fin n) : Prop := i ∉ s.queue.items.toList

def Boundary {n : Nat} (out : IndexedAdjacency.Rows n) (s : State n) : Prop :=
  Invariant out s ∧ s.queue.cursor = s.queue.items.size ∧
    ∀ i, active s i → ∃ j, edge out i j ∧ active s j

def seedTimed {n : Nat} (c : WorkQueue.Prices) (s : State n) (seeds :
    List (Fin n)) : State n × Nat :=
  let r := SeededPropagation.seedTimed c s.queue seeds
  (⟨r.1, s.counts⟩, r.2 + 1)

theorem seedTimed_mem {n : Nat} (c : WorkQueue.Prices) (s : State n)
    (seeds : List (Fin n)) (i : Fin n) :
    i ∈ (seedTimed c s seeds).1.queue.items.toList ↔ i ∈ s.queue.items.toList ∨ i ∈ seeds :=
  SeededPropagation.seedTimed_mem c s.queue seeds i

theorem seedTimed_invariant {n : Nat} (c : WorkQueue.Prices) (out : IndexedAdjacency.Rows n)
    (s : State n) (hi : Invariant out s) (seeds : List (Fin n)) :
    Invariant out (seedTimed c s seeds).1 := by
  intro i
  simpa only [seedTimed, SeededPropagation.seedTimed_done] using hi i

theorem seedTimed_covered {n : Nat} (c : WorkQueue.Prices) (s : State n)
    (he : s.queue.cursor = s.queue.items.size) (seeds : List (Fin n)) :
    RelativePropagation.Covered (fun i => i ∈ s.queue.items.toList) (seedTimed c s seeds).1 := by
  intro i hi
  simpa only [seedTimed, SeededPropagation.seedTimed_done, done_eq_items s.queue he] using hi

theorem seedTimed_settled {n : Nat} (c : WorkQueue.Prices) (out : IndexedAdjacency.Rows n)
    (owner : Fin n → Bool) (player : Bool) (s : State n) (hs : Boundary out s)
    (seeds : List (Fin n)) :
    RelativePropagation.Settled out owner player (fun i => i ∈ s.queue.items.toList)
      (seedTimed c s seeds).1 := by
  constructor
  · intro i j _ _ ha hd
    have hj : j ∈ s.queue.items.toList := by
      simpa only [seedTimed, SeededPropagation.seedTimed_done,
        done_eq_items s.queue hs.2.1] using hd
    exact (ha hj).elim
  · intro i hz
    by_cases hm : i ∈ s.queue.items.toList
    · exact (seedTimed_mem c s seeds i).mpr (Or.inl hm)
    · obtain ⟨j, he, hj⟩ := hs.2.2 i hm
      have hz' : degree s.counts i = 0 := hz
      have hd := invariant_zero_fin out s hs.1 i hz' j he
      rw [done_eq_items s.queue hs.2.1] at hd
      exact (hj hd).elim

def phaseTimed {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (pred : IndexedAdjacency.Rows n) (hp : Bounded pred) (s : State n)
    (seeds : List (Fin n)) : State n × Nat :=
  let q := seedTimed c.queue s seeds
  let r := runTimed c owner player pred hp (n - q.1.queue.cursor) q.1
  (r.1, q.2 + r.2 + 1)

theorem phaseTimed_invariant {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (out pred : IndexedAdjacency.Rows n) (hp : Bounded pred)
    (hm : ∀ i j : Fin n, (IndexedAdjacency.read pred j).count i.val =
      (IndexedAdjacency.read out i).count j.val) (s : State n) (hi : Invariant out s)
    (seeds : List (Fin n)) : Invariant out (phaseTimed c owner player pred hp s seeds).1 :=
  runTimed_invariant c owner player out pred hp hm _ _ (seedTimed_invariant c.queue out s hi seeds)

theorem phaseTimed_exhausted {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (pred : IndexedAdjacency.Rows n) (hp : Bounded pred) (s : State n) (seeds : List (Fin n)) :
    (phaseTimed c owner player pred hp s seeds).1.queue.cursor =
      (phaseTimed c owner player pred hp s seeds).1.queue.items.size := by
  have hc := WorkQueue.cursor_le (seedTimed c.queue s seeds).1.queue
  exact runTimed_exhausted c owner player pred hp _ _ (by omega)

theorem phaseTimed_mono {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (pred : IndexedAdjacency.Rows n) (hp : Bounded pred) (s : State n)
    (seeds : List (Fin n)) (i : Fin n) (hi : i ∈ s.queue.items.toList) :
    i ∈ (phaseTimed c owner player pred hp s seeds).1.queue.items.toList :=
  runTimed_mono c owner player pred hp _ _ i ((seedTimed_mem c.queue s seeds i).mpr (Or.inl hi))

theorem phaseTimed_relative_iff {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (out pred : IndexedAdjacency.Rows n) (hb : Bounded out) (hp : Bounded pred)
    (hm : ∀ i j : Fin n, (IndexedAdjacency.read pred j).count i.val =
      (IndexedAdjacency.read out i).count j.val) (s : State n) (hs : Boundary out s)
    (seeds : List (Fin n)) (i : Fin n) :
    (active s i ∧ i ∈ (phaseTimed c owner player pred hp s seeds).1.queue.items.toList) ↔
      RelativeAttractor.Region (edge out) owner player (active s) seeds i := by
  have hc := WorkQueue.cursor_le (seedTimed c.queue s seeds).1.queue
  apply RelativePropagation.runTimed_region_iff c owner player out pred hb hp hm
    (fun i => i ∈ s.queue.items.toList) _ (seedTimed c.queue s seeds).1
    (seedTimed_invariant c.queue out s hs.1 seeds)
    (seedTimed_covered c.queue s hs.2.1 seeds)
    (seedTimed_settled c.queue out owner player s hs seeds) seeds
  · intro j hj _; exact (seedTimed_mem c.queue s seeds j).mpr (Or.inr hj)
  · intro j ha hj
    have hseed := ((seedTimed_mem c.queue s seeds j).mp hj).resolve_left ha
    exact RelativeAttractor.region_seed (edge out) owner player (active s) seeds j hseed ha
  · omega

theorem phaseTimed_boundary {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (out pred : IndexedAdjacency.Rows n) (hb : Bounded out) (hp : Bounded pred)
    (hm : ∀ i j : Fin n, (IndexedAdjacency.read pred j).count i.val =
      (IndexedAdjacency.read out i).count j.val) (s : State n) (hs : Boundary out s)
    (seeds : List (Fin n)) : Boundary out (phaseTimed c owner player pred hp s seeds).1 := by
  refine ⟨phaseTimed_invariant c owner player out pred hp hm s hs.1 seeds,
    phaseTimed_exhausted c owner player pred hp s seeds, ?_⟩
  intro i hi
  have ha : active s i := fun h => hi (phaseTimed_mono c owner player pred hp s seeds i h)
  have hn : ¬ RelativeAttractor.Region (edge out) owner player (active s) seeds i :=
    fun h => hi ((phaseTimed_relative_iff c owner player out pred hb hp hm s hs seeds i).mpr h).2
  obtain ⟨j, he, hj, hnr⟩ := RelativeAttractor.outside_total (edge out) owner player
    (active s) seeds hs.2.2 i ha hn
  exact ⟨j, he, fun h => hnr ((phaseTimed_relative_iff c owner player out pred
    hb hp hm s hs seeds j).mp ⟨hj, h⟩)⟩

theorem seedTimed_potential {n : Nat} (c : Prices) (pred : IndexedAdjacency.Rows n)
    (s : State n) (seeds : List (Fin n)) :
    PropagationAmortized.potential c pred (seedTimed c.queue s seeds).1 =
      PropagationAmortized.potential c pred s := by
  simp only [PropagationAmortized.potential, remainingWork, seedTimed,
    SeededPropagation.seedTimed_cursor, SeededPropagation.seedTimed_done]

theorem phaseTimed_potential {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (pred : IndexedAdjacency.Rows n) (hp : Bounded pred) (s : State n) (seeds : List (Fin n)) :
    (phaseTimed c owner player pred hp s seeds).2 +
      PropagationAmortized.potential c pred (phaseTimed c owner player pred hp s seeds).1 ≤
      WorkQueue.popUnit c.queue + 5 + (WorkQueue.requestUnit c.queue + 3) * seeds.length +
        PropagationAmortized.potential c pred s := by
  have hr := PropagationAmortized.runTimed_potential c owner player pred hp
    (n - (seedTimed c.queue s seeds).1.queue.cursor) (seedTimed c.queue s seeds).1
  rw [seedTimed_potential] at hr
  have hs := SeededPropagation.seedTimed_cost c.queue s.queue seeds
  have hsc : (seedTimed c.queue s seeds).2 ≤ 2 +
      (WorkQueue.requestUnit c.queue + 3) * seeds.length := by
    change (SeededPropagation.seedTimed c.queue s.queue seeds).2 + 1 ≤ _
    omega
  simp only [phaseTimed]
  omega

def seedCount {n : Nat} : List (Bool × List (Fin n)) → Nat
  | [] => 0
  | q :: qs => q.2.length + seedCount qs

def phasesTimed {n : Nat} (c : Prices) (owner : Fin n → Bool)
    (pred : IndexedAdjacency.Rows n) (hp : Bounded pred) :
    List (Bool × List (Fin n)) → State n → State n × Nat
  | [], s => (s, 1)
  | q :: qs, s =>
      let r := phaseTimed c owner q.1 pred hp s q.2
      let t := phasesTimed c owner pred hp qs r.1
      (t.1, r.2 + t.2 + 3)

theorem phasesTimed_boundary {n : Nat} (c : Prices) (owner : Fin n → Bool)
    (out pred : IndexedAdjacency.Rows n) (hb : Bounded out) (hp : Bounded pred)
    (hm : ∀ i j : Fin n, (IndexedAdjacency.read pred j).count i.val =
      (IndexedAdjacency.read out i).count j.val) (qs : List (Bool × List (Fin n)))
    (s : State n) (hs : Boundary out s) : Boundary out (phasesTimed c owner pred hp qs s).1 := by
  induction qs generalizing s with
  | nil => exact hs
  | cons q qs ih => exact ih _ (phaseTimed_boundary c owner q.1 out pred hb hp hm s hs q.2)

theorem phasesTimed_potential {n : Nat} (c : Prices) (owner : Fin n → Bool)
    (pred : IndexedAdjacency.Rows n) (hp : Bounded pred) (qs : List (Bool × List (Fin n)))
    (s : State n) :
    (phasesTimed c owner pred hp qs s).2 +
      PropagationAmortized.potential c pred (phasesTimed c owner pred hp qs s).1 ≤
      1 + (WorkQueue.popUnit c.queue + 8) * qs.length +
        (WorkQueue.requestUnit c.queue + 3) * seedCount qs + PropagationAmortized.potential
          c pred s := by
  induction qs generalizing s with
  | nil => simp [phasesTimed, seedCount]
  | cons q qs ih =>
      have hp' := phaseTimed_potential c owner q.1 pred hp s q.2
      have ht := ih (phaseTimed c owner q.1 pred hp s q.2).1
      simp only [phasesTimed, seedCount, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

theorem phasesTimed_cost {n : Nat} (c : Prices) (owner : Fin n → Bool)
    (pred : IndexedAdjacency.Rows n) (hp : Bounded pred) (qs : List (Bool × List (Fin n)))
    (s : State n) : (phasesTimed c owner pred hp qs s).2 ≤
      1 + (WorkQueue.popUnit c.queue + 8) * qs.length +
        (WorkQueue.requestUnit c.queue + 3) * seedCount qs + vertexUnit c * n +
          arcUnit c * IndexedRowMass.mass pred := by
  have h := phasesTimed_potential c owner pred hp qs s
  have hp' := PropagationAmortized.potential_le c pred s
  omega

end ATLWeakGames.PersistentAttractor
