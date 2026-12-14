import ATLWeakGames.PhaseWinning
import ATLWeakGames.LabelledRegionSafety

/-!
# Correctness of the player labels

The initial winning invariant holds on empty regions. Relative ranks extend it to each
phase, yielding winning strategies for the assigned vertices.
-/
namespace ATLWeakGames.LabelledWinning

open LabelledPropagation LabelledRegionSafety
open IndexedSolverData (Bounded)

def Winning {n : Nat} (out : IndexedAdjacency.Rows n) (owner : Fin n → Bool)
    (colour : Fin n → Nat) (s : State n) : Prop :=
  ∀ q, PhaseWinning.Dominion (PropagationMembership.edge out) owner colour q (Region s q)

variable {n : Nat} (c : CounterPropagation.Prices) (l : IndexedAdjacency.Prices)
variable (owner : Fin n → Bool) (out pred : IndexedAdjacency.Rows n)
variable (hb : Bounded out) (hp : Bounded pred)
variable (hm : ∀ i j : Fin n, (IndexedAdjacency.read pred j).count i.val =
  (IndexedAdjacency.read out i).count j.val)

include hb hm

theorem phase_winning (colour : Fin n → Nat)
    (hmono : ∀ i j, PropagationMembership.edge out i j → colour i ≤ colour j)
    (k : Nat) (player : Bool) (hparity : player = decide (k % 2 = 0))
    (s : State n) (hs : Safe out owner s) (hbound :
      ScheduledPropagation.PriorityBound colour (k + 1) s.core)
    (hw : Winning out owner colour s) (seeds : List (Fin n))
    (hseed : ∀ i, i ∈ seeds ↔ colour i = k) :
    Winning out owner colour (LabelledAttractor.phaseTimed c l owner player pred hp s seeds).1 := by
  have hstable := PhaseRegionSafety.top_seed_stable (PropagationMembership.edge out)
    (PersistentAttractor.active s.core) colour k hmono hbound seeds hseed
  have hd := PhaseWinning.phase_dominions (PropagationMembership.edge out) owner colour
    (PersistentAttractor.active s.core) (Region s) (List.finRange n) (by simp)
    (inactive_covered s hs.2.1 hs.1.2.1) (fun q => region_inactive s hs.2.1 hs.1.2.1 q)
    hs.2.2.1 hs.2.2.2 hs.1.2.2 player k seeds hseed hstable hparity.symm hw
  intro q
  exact PhaseWinning.dominion_congr (PropagationMembership.edge out) owner colour q _ _
    (fun i => (phase_region_iff c l owner out pred hb hp hm player s hs.1 hs.2.1
      seeds q i).symm) (hd q)

theorem phases_winning (colour : Fin n → Nat)
    (hmono : ∀ i j, PropagationMembership.edge out i j → colour i ≤ colour j)
    (k : Nat) (qs : List (Bool × List (Fin n))) (hq : PrioritySchedule.Ordered colour k qs)
    (s : State n) (hs : Safe out owner s) (hbound :
      ScheduledPropagation.PriorityBound colour k s.core)
    (hw : Winning out owner colour s) :
    Winning out owner colour (LabelledAttractor.phasesTimed c l owner pred hp qs s).1 := by
  induction k generalizing qs s with
  | zero =>
      cases qs with
      | nil => exact hw
      | cons q qs => exact False.elim hq
  | succ k ih =>
      cases qs with
      | nil => exact False.elim hq
      | cons q qs =>
          have hseed := PhaseRegionSafety.top_seed_stable (PropagationMembership.edge out)
            (PersistentAttractor.active s.core) colour k hmono hbound q.2 hq.2.1
          have hsafe := phase_safe c l owner out pred hb hp hm q.1 s hs q.2 hseed
          have hnext : ScheduledPropagation.PriorityBound colour k
              (LabelledAttractor.phaseTimed c l owner q.1 pred hp s q.2).1.core := by
            rw [LabelledAttractor.phaseTimed_core]
            exact ScheduledPropagation.phaseTimed_priorityBound c owner q.1
              pred hp colour k s.core hbound
              q.2 (fun i hi => (hq.2.1 i).mpr hi)
          have hwin := phase_winning c l owner out pred hb hp hm colour hmono
            k q.1 hq.1 s hs hbound hw q.2 hq.2.1
          exact ih qs hq.2.2 (LabelledAttractor.phaseTimed c l owner q.1 pred
            hp s q.2).1 hsafe hnext hwin

end ATLWeakGames.LabelledWinning
