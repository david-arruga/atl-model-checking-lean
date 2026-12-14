import ATLWeakGames.PhaseRegionSafety
import ATLWeakGames.LabelledAttractor
import ATLWeakGames.ScheduledPropagation

/-!
# Safety of the stored regions

Induction over descending phases relates each newly assigned region to its relative
attractor and controls exits into previously assigned regions.
-/
namespace ATLWeakGames.LabelledRegionSafety

open LabelledPropagation
open IndexedSolverData (Bounded)

def Region {n : Nat} (s : State n) (player : Bool) (i : Fin n) : Prop :=
  PhaseLabels.read s.labels i = some player

def Safe {n : Nat} (out : IndexedAdjacency.Rows n) (owner : Fin n → Bool) (s : State n) : Prop :=
  PersistentAttractor.Boundary out s.core ∧ Assigned s ∧
    PhaseRegionSafety.Guard (PropagationMembership.edge out) owner
      (PersistentAttractor.active s.core) (Region s) ∧
    ∀ player, PhaseRegionSafety.ClosedFor (PropagationMembership.edge out) owner player
      (Region s player)

theorem region_disjoint {n : Nat} (s : State n) (p q : Bool) (i : Fin n)
    (hp : Region s p i) (hq : Region s q i) : p = q :=
  Option.some.inj (hp.symm.trans hq)

theorem region_inactive {n : Nat} (s : State n) (ha : Assigned s)
    (he : s.core.queue.cursor = s.core.queue.items.size) (player : Bool)
    (i : Fin n) (hi : Region s player i) : ¬ PersistentAttractor.active s.core i := by
  have hm := (ha i).mp ⟨player, hi⟩
  rw [PropagationMembership.done_eq_items _ he] at hm
  exact fun hn => hn hm

theorem inactive_covered {n : Nat} (s : State n) (ha : Assigned s)
    (he : s.core.queue.cursor = s.core.queue.items.size) (i : Fin n)
    (hi : ¬ PersistentAttractor.active s.core i) : ∃ player, Region s player i := by
  classical
  apply (ha i).mpr
  rw [PropagationMembership.done_eq_items _ he]
  by_contra hn
  exact hi hn

variable {n : Nat} (c : CounterPropagation.Prices) (l : IndexedAdjacency.Prices)
variable (owner : Fin n → Bool) (out pred : IndexedAdjacency.Rows n)
variable (hb : Bounded out) (hp : Bounded pred)
variable (hm : ∀ i j : Fin n, (IndexedAdjacency.read pred j).count i.val =
  (IndexedAdjacency.read out i).count j.val)

include hb hm

theorem phase_region_iff (player : Bool) (s : State n)
    (hs : PersistentAttractor.Boundary out s.core) (ha : Assigned s)
    (seeds : List (Fin n)) (w : Bool) (i : Fin n) :
    Region (LabelledAttractor.phaseTimed c l owner player pred hp s seeds).1 w i ↔
      PhaseRegionSafety.Expand (Region s) player
        (RelativeAttractor.Region (PropagationMembership.edge out) owner player
          (PersistentAttractor.active s.core) seeds) w i := by
  classical
  by_cases hold : i ∈ s.core.queue.items.toList
  · have he := LabelledAttractor.phaseTimed_old_read c l owner player pred hp s hs.2.1 seeds i hold
    constructor
    · intro hi
      exact Or.inl (he.symm.trans hi)
    · intro hi
      rcases hi with hi | ⟨_, hr⟩
      · exact he.trans hi
      · exact (RelativeAttractor.region_active (PropagationMembership.edge out) owner player
          (PersistentAttractor.active s.core) seeds i hr hold).elim
  · have hre := LabelledAttractor.phaseTimed_relative_label c l owner player out pred hb hp hm
      s hs ha seeds i hold w
    constructor
    · intro hi
      exact Or.inr (hre.mp hi)
    · intro hi
      rcases hi with hi | hr
      · exact (region_inactive s ha hs.2.1 w i hi hold).elim
      · exact hre.mpr hr

theorem phase_active_iff (player : Bool) (s : State n)
    (hs : PersistentAttractor.Boundary out s.core) (seeds : List (Fin n)) (i : Fin n) :
    PersistentAttractor.active (LabelledAttractor.phaseTimed c l owner player
      pred hp s seeds).1.core i ↔
      PersistentAttractor.active s.core i ∧
        ¬ RelativeAttractor.Region (PropagationMembership.edge out) owner player
          (PersistentAttractor.active s.core) seeds i := by
  rw [LabelledAttractor.phaseTimed_core]
  have hre := PersistentAttractor.phaseTimed_relative_iff c owner player out
    pred hb hp hm s.core hs seeds i
  constructor
  · intro hi
    refine ⟨fun hold => hi (PersistentAttractor.phaseTimed_mono c owner player
      pred hp s.core seeds i hold), ?_⟩
    exact fun hr => hi (hre.mpr hr).2
  · rintro ⟨ha, hn⟩ hi
    exact hn (hre.mp ⟨ha, hi⟩)

theorem phase_guard (player : Bool) (s : State n)
    (hs : PersistentAttractor.Boundary out s.core) (ha : Assigned s)
    (hg : PhaseRegionSafety.Guard (PropagationMembership.edge out) owner
      (PersistentAttractor.active s.core) (Region s)) (seeds : List (Fin n)) :
    PhaseRegionSafety.Guard (PropagationMembership.edge out) owner
      (PersistentAttractor.active (LabelledAttractor.phaseTimed c l owner player
        pred hp s seeds).1.core)
      (Region (LabelledAttractor.phaseTimed c l owner player pred hp s seeds).1) := by
  intro i hi j he hj
  exact PhaseRegionSafety.guard_after (PropagationMembership.edge out) owner
    (PersistentAttractor.active s.core) (Region s) hg player seeds i
    ((phase_active_iff c l owner out pred hb hp hm player s hs seeds i).mp hi) j he
    ((phase_region_iff c l owner out pred hb hp hm player s hs ha seeds (owner i) j).mp hj)

theorem phase_closed (player : Bool) (s : State n) (hs : Safe out owner s)
    (seeds : List (Fin n))
    (hseed : ∀ i, i ∈ seeds → ∀ j, PropagationMembership.edge out i j →
      PersistentAttractor.active s.core j → j ∈ seeds) :
    ∀ q, PhaseRegionSafety.ClosedFor (PropagationMembership.edge out) owner q
      (Region (LabelledAttractor.phaseTimed c l owner player pred hp s seeds).1 q) := by
  have h := PhaseRegionSafety.expanded_closed (PropagationMembership.edge out) owner
    (PersistentAttractor.active s.core) (Region s)
    (inactive_covered s hs.2.1 hs.1.2.1) hs.2.2.1 hs.2.2.2 player seeds hs.1.2.2 hseed
  intro q i hi
  have hri := (phase_region_iff c l owner out pred hb hp hm player s hs.1 hs.2.1 seeds q i).mp hi
  refine ⟨?_, ?_⟩
  · intro ho
    obtain ⟨j, he, hj⟩ := (h q i hri).1 ho
    exact ⟨j, he, (phase_region_iff c l owner out pred hb hp hm player s hs.1
      hs.2.1 seeds q j).mpr hj⟩
  · intro ho j he
    exact (phase_region_iff c l owner out pred hb hp hm player s hs.1 hs.2.1 seeds q j).mpr
      ((h q i hri).2 ho j he)

theorem phase_safe (player : Bool) (s : State n) (hs : Safe out owner s)
    (seeds : List (Fin n))
    (hseed : ∀ i, i ∈ seeds → ∀ j, PropagationMembership.edge out i j →
      PersistentAttractor.active s.core j → j ∈ seeds) :
    Safe out owner (LabelledAttractor.phaseTimed c l owner player pred hp s seeds).1 := by
  refine ⟨?_, LabelledAttractor.phaseTimed_assigned c l owner player pred hp s hs.2.1 seeds,
    phase_guard c l owner out pred hb hp hm player s hs.1 hs.2.1 hs.2.2.1 seeds,
    phase_closed c l owner out pred hb hp hm player s hs seeds hseed⟩
  rw [LabelledAttractor.phaseTimed_core]
  exact PersistentAttractor.phaseTimed_boundary c owner player out pred hb hp hm s.core hs.1 seeds

theorem phases_safe (colour : Fin n → Nat)
    (hmono : ∀ i j, PropagationMembership.edge out i j → colour i ≤ colour j)
    (k : Nat) (qs : List (Bool × List (Fin n))) (hq : PrioritySchedule.Ordered colour k qs)
    (s : State n) (hs : Safe out owner s) (hbound :
      ScheduledPropagation.PriorityBound colour k s.core) :
    Safe out owner (LabelledAttractor.phasesTimed c l owner pred hp qs s).1 := by
  induction k generalizing qs s with
  | zero =>
      cases qs with
      | nil => exact hs
      | cons q qs => exact False.elim hq
  | succ k ih =>
      cases qs with
      | nil => exact False.elim hq
      | cons q qs =>
          have hseed : ∀ i, i ∈ q.2 → ∀ j, PropagationMembership.edge out i j →
              PersistentAttractor.active s.core j → j ∈ q.2 :=
            PhaseRegionSafety.top_seed_stable (PropagationMembership.edge out)
              (PersistentAttractor.active s.core) colour k hmono hbound q.2 hq.2.1
          have hsafe := phase_safe c l owner out pred hb hp hm q.1 s hs q.2 hseed
          have hnext : ScheduledPropagation.PriorityBound colour k
              (LabelledAttractor.phaseTimed c l owner q.1 pred hp s q.2).1.core := by
            rw [LabelledAttractor.phaseTimed_core]
            exact ScheduledPropagation.phaseTimed_priorityBound c owner q.1
              pred hp colour k s.core hbound
              q.2 (fun i hi => (hq.2.1 i).mpr hi)
          exact ih qs hq.2.2 (LabelledAttractor.phaseTimed c l owner q.1 pred
            hp s q.2).1 hsafe hnext

end ATLWeakGames.LabelledRegionSafety
