import ATLWeakGames.LabelledRegionSafety
import ATLWeakGames.OriginLabelledSchedule

/-!
# Closure of the assigned regions

The player assigned to a region has a strategy to stay in it. The eventual-priority
condition additionally requires a progress argument.
-/
namespace ATLWeakGames.OriginRegionSafety

open ATLExecutable ACGFiniteEnumeration
open LabelledRegionSafety

variable {P Agt : Type} {n : Nat}
variable (C : CGS P Agt (Fin n)) (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt]
variable {E : Listing C} {letter : Fin n → P → Bool}

theorem initial_safe (r : CounterPropagation.Prices) (l : IndexedAdjacency.Prices)
    (b : OriginSolverData.Bundle C p E letter) :
    Safe b.game.values.graph.rows (OriginPropagation.owner C p b)
      (⟨(OriginPropagation.initTimed C p r.queue b).1.state,
        (PhaseLabels.emptyTimed l b.game.values.graph.vertexCount).1⟩ :
          LabelledPropagation.State _) := by
  have hempty : ∀ q i, ¬ Region
      (⟨(OriginPropagation.initTimed C p r.queue b).1.state,
        (PhaseLabels.emptyTimed l b.game.values.graph.vertexCount).1⟩ :
          LabelledPropagation.State _) q i := by
    intro q i hi
    change PhaseLabels.read (PhaseLabels.emptyTimed l b.game.values.graph.vertexCount).1 i =
      some q at hi
    rw [PhaseLabels.read_empty] at hi
    cases hi
  refine ⟨OriginPersistentAttractor.initial_boundary C p r.queue b,
    OriginLabelledSchedule.initial_assigned C p r l b, ?_, ?_⟩
  · intro i _ j _ hj
    exact hempty (OriginPropagation.owner C p b i) j hj
  · intro q i hi
    exact (hempty q i hi).elim

theorem runTimed_safe (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices)
    (l : IndexedAdjacency.Prices) (b : OriginSolverData.Bundle C p E letter) :
    Safe b.game.values.graph.rows (OriginPropagation.owner C p b)
      (OriginLabelledSchedule.runTimed C p g r l b).1 := by
  apply LabelledRegionSafety.phases_safe r l (OriginPropagation.owner C p b)
    b.game.values.graph.rows b.data.predecessors (OriginSolverData.rows_bounded C p b.game)
    b.bounded_ok b.multiplicity_ok
    (fun i => (OriginMetadata.read C p b.game.values i).colour)
    (ConstructedWeakGame.colour_nondecreasing C p b.game)
    (OriginPrioritySchedule.bucketCount C p b) (OriginPrioritySchedule.scheduleTimed C p g b).1
    (OriginPrioritySchedule.scheduleTimed_ordered C p g b)
    (⟨(OriginPropagation.initTimed C p r.queue b).1.state,
      (PhaseLabels.emptyTimed l b.game.values.graph.vertexCount).1⟩ : LabelledPropagation.State _)
    (initial_safe C p r l b)
  intro i _
  exact (OriginPrioritySchedule.colour C p b i).isLt

theorem runTimed_closed (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices)
    (l : IndexedAdjacency.Prices) (b : OriginSolverData.Bundle C p E letter) (player : Bool) :
    PhaseRegionSafety.ClosedFor (ConstructedWeakGame.game C p b.game).arena.E
      (OriginPropagation.owner C p b) player
      (Region (OriginLabelledSchedule.runTimed C p g r l b).1 player) :=
  (runTimed_safe C p g r l b).2.2.2 player

theorem runTimed_owned_successor (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices)
    (l : IndexedAdjacency.Prices) (b : OriginSolverData.Bundle C p E letter) (player : Bool)
    (i : Fin b.game.values.graph.vertexCount)
    (hi : Region (OriginLabelledSchedule.runTimed C p g r l b).1 player i)
    (ho : OriginPropagation.owner C p b i = player) :
    ∃ j, (ConstructedWeakGame.game C p b.game).arena.E i j ∧
      Region (OriginLabelledSchedule.runTimed C p g r l b).1 player j :=
  (runTimed_closed C p g r l b player i hi).1 ho

theorem runTimed_opponent_successor (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices)
    (l : IndexedAdjacency.Prices) (b : OriginSolverData.Bundle C p E letter) (player : Bool)
    (i : Fin b.game.values.graph.vertexCount)
    (hi : Region (OriginLabelledSchedule.runTimed C p g r l b).1 player i)
    (ho : OriginPropagation.owner C p b i ≠ player)
    (j : Fin b.game.values.graph.vertexCount) (he :
      (ConstructedWeakGame.game C p b.game).arena.E i j) :
    Region (OriginLabelledSchedule.runTimed C p g r l b).1 player j :=
  (runTimed_closed C p g r l b player i hi).2 ho j he

theorem runTimed_unique_region (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices)
    (l : IndexedAdjacency.Prices) (b : OriginSolverData.Bundle C p E letter)
    (i : Fin b.game.values.graph.vertexCount) :
    ∃! player, Region (OriginLabelledSchedule.runTimed C p g r l b).1 player i := by
  obtain ⟨player, hi⟩ := OriginLabelledSchedule.runTimed_all_assigned C p g r l b i
  exact ⟨player, hi, fun q hq => region_disjoint _ q player i hq hi⟩

theorem runTimed_staying_strategy (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices)
    (l : IndexedAdjacency.Prices) (b : OriginSolverData.Bundle C p E letter) (player : Bool) :
    ∃ sigma : Fin b.game.values.graph.vertexCount → Fin b.game.values.graph.vertexCount,
      (∀ i, (ConstructedWeakGame.game C p b.game).arena.E i (sigma i)) ∧
        ∀ rho, AttractorStrategies.Follows (ConstructedWeakGame.game C p b.game).arena.E
          (OriginPropagation.owner C p b) player sigma rho →
          Region (OriginLabelledSchedule.runTimed C p g r l b).1 player (rho 0) →
          ∀ k, Region (OriginLabelledSchedule.runTimed C p g r l b).1 player (rho k) :=
  PhaseRegionSafety.staying_strategy (ConstructedWeakGame.game C p b.game).arena.E
    (OriginPropagation.owner C p b) player _ (runTimed_closed C p g r l b player) b.game.total_ok

end ATLWeakGames.OriginRegionSafety
