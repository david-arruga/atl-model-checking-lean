import ATLWeakGames.PrioritySchedule

/-!
# Coverage of the descending schedule

The phases exhaust the active set. This establishes coverage; identifying the winner of a
removed vertex additionally uses its phase label.
-/
namespace ATLWeakGames.ScheduledPropagation

open CounterPropagation PersistentAttractor

def PriorityBound {n : Nat} (colour : Fin n → Nat) (k : Nat) (s : State n) : Prop :=
  ∀ i, active s i → colour i < k

theorem phaseTimed_seed {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (pred : IndexedAdjacency.Rows n) (hp : IndexedSolverData.Bounded pred)
    (s : State n) (seeds : List (Fin n)) (i : Fin n) (hi : i ∈ seeds) :
    i ∈ (phaseTimed c owner player pred hp s seeds).1.queue.items.toList :=
  PropagationMembership.runTimed_mono c owner player pred hp _ _ i
    ((seedTimed_mem c.queue s seeds i).mpr (Or.inr hi))

theorem phaseTimed_priorityBound {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (pred : IndexedAdjacency.Rows n) (hp : IndexedSolverData.Bounded pred)
    (colour : Fin n → Nat) (k : Nat) (s : State n) (hs : PriorityBound colour (k + 1) s)
    (seeds : List (Fin n)) (hseed : ∀ i, colour i = k → i ∈ seeds) :
    PriorityBound colour k (phaseTimed c owner player pred hp s seeds).1 := by
  intro i hi
  have ha : active s i := fun h => hi (phaseTimed_mono c owner player pred hp s seeds i h)
  have hb := hs i ha
  have hn : colour i ≠ k := fun h => hi (phaseTimed_seed c owner player pred hp s seeds i
    (hseed i h))
  omega

theorem phasesTimed_exhaustive {n : Nat} (c : Prices) (owner : Fin n → Bool)
    (pred : IndexedAdjacency.Rows n) (hp : IndexedSolverData.Bounded pred)
    (colour : Fin n → Nat) (k : Nat) (qs : List (Bool × List (Fin n)))
    (hq : PrioritySchedule.Ordered colour k qs) (s : State n) (hs : PriorityBound colour k s) :
    ∀ i, i ∈ (phasesTimed c owner pred hp qs s).1.queue.items.toList := by
  induction k generalizing qs s with
  | zero =>
      cases qs with
      | nil =>
          intro i
          by_contra hi
          have hb := hs i hi
          omega
      | cons q qs => exact False.elim hq
  | succ k ih =>
      cases qs with
      | nil => exact False.elim hq
      | cons q qs =>
          exact ih qs hq.2.2 (phaseTimed c owner q.1 pred hp s q.2).1
            (phaseTimed_priorityBound c owner q.1 pred hp colour k s hs q.2
              (fun i hi => (hq.2.1 i).mpr hi))

theorem generated_exhaustive {n B : Nat} (g : PriorityBuckets.Prices) (c : Prices)
    (owner : Fin n → Bool) (pred : IndexedAdjacency.Rows n) (hp : IndexedSolverData.Bounded pred)
    (colour : Fin n → Fin B) (s : State n) :
    ∀ i, i ∈ (phasesTimed c owner pred hp (PrioritySchedule.prepareTimed g
      colour).1 s).1.queue.items.toList :=
  phasesTimed_exhaustive c owner pred hp (fun i => (colour i).val) B _
    (PrioritySchedule.prepareTimed_ordered g colour) s (fun i _ => (colour i).isLt)

end ATLWeakGames.ScheduledPropagation
