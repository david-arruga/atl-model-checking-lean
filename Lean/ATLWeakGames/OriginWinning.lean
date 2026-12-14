import ATLWeakGames.LabelledWinning
import ATLWeakGames.OriginRegionSafety
import ATLWeakGames.OriginAttractorStrategies

/-!
# Positional winners in the constructed game

The stored phase labels characterize the two winning regions for the eventual-priority
objective. The proof constructs strategies from the phase invariants.
-/
namespace ATLWeakGames.OriginWinning

open ATLExecutable ACGFiniteEnumeration LabelledRegionSafety

variable {P Agt : Type} {n : Nat}
variable (C : CGS P Agt (Fin n)) (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt]
variable {E : Listing C} {letter : Fin n → P → Bool}

theorem initial_winning (r : CounterPropagation.Prices) (l : IndexedAdjacency.Prices)
    (b : OriginSolverData.Bundle C p E letter) :
    LabelledWinning.Winning b.game.values.graph.rows (OriginPropagation.owner C p b)
      (fun i => (OriginMetadata.read C p b.game.values i).colour)
      (⟨(OriginPropagation.initTimed C p r.queue b).1.state,
        (PhaseLabels.emptyTimed l b.game.values.graph.vertexCount).1⟩ :
          LabelledPropagation.State _) := by
  intro q
  apply PhaseWinning.dominion_congr (PropagationMembership.edge b.game.values.graph.rows)
    (OriginPropagation.owner C p b) _ q (fun _ => False) _ _
    (PhaseWinning.dominion_empty _ _ _ q b.game.total_ok)
  intro i
  constructor
  · intro hi; exact hi.elim
  · intro hi
    change PhaseLabels.read (PhaseLabels.emptyTimed l b.game.values.graph.vertexCount).1 i =
      some q at hi
    rw [PhaseLabels.read_empty] at hi
    cases hi

theorem runTimed_winning (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices)
    (l : IndexedAdjacency.Prices) (b : OriginSolverData.Bundle C p E letter) :
    LabelledWinning.Winning b.game.values.graph.rows (OriginPropagation.owner C p b)
      (fun i => (OriginMetadata.read C p b.game.values i).colour)
      (OriginLabelledSchedule.runTimed C p g r l b).1 :=
  LabelledWinning.phases_winning r l (OriginPropagation.owner C p b)
    b.game.values.graph.rows b.data.predecessors (OriginSolverData.rows_bounded C p b.game)
    b.bounded_ok b.multiplicity_ok
    (fun i => (OriginMetadata.read C p b.game.values i).colour)
    (ConstructedWeakGame.colour_nondecreasing C p b.game)
    (OriginPrioritySchedule.bucketCount C p b) (OriginPrioritySchedule.scheduleTimed C p g b).1
    (OriginPrioritySchedule.scheduleTimed_ordered C p g b)
    (⟨(OriginPropagation.initTimed C p r.queue b).1.state,
      (PhaseLabels.emptyTimed l b.game.values.graph.vertexCount).1⟩ : LabelledPropagation.State _)
    (OriginRegionSafety.initial_safe C p r l b)
    (fun i _ => (OriginPrioritySchedule.colour C p b i).isLt) (initial_winning C p r l b)

theorem label_true_wins (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices)
    (l : IndexedAdjacency.Prices) (b : OriginSolverData.Bundle C p E letter)
    (i : Fin b.game.values.graph.vertexCount)
    (hi : Region (OriginLabelledSchedule.runTimed C p g r l b).1 true i) :
    WinningRegionAcc (ConstructedWeakGame.game C p b.game) i := by
  obtain ⟨sigma, hlegal, _, hwin⟩ := runTimed_winning C p g r l b true
  refine ⟨sigma, fun j _ => hlegal j, ?_⟩
  intro rho hr
  have hstart : Region (OriginLabelledSchedule.runTimed C p g r l b).1 true (rho 0) := by
    simpa only [hr.1] using hi
  exact (PhaseWinning.eventuallyFor_true_iff _ rho).mp
    (hwin rho ((OriginAttractorStrategies.follows_accept_iff C p b sigma rho).mpr hr.2) hstart)

theorem label_false_wins (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices)
    (l : IndexedAdjacency.Prices) (b : OriginSolverData.Bundle C p E letter)
    (i : Fin b.game.values.graph.vertexCount)
    (hi : Region (OriginLabelledSchedule.runTimed C p g r l b).1 false i) :
    WinningRegionRej (ConstructedWeakGame.game C p b.game) i := by
  obtain ⟨sigma, hlegal, _, hwin⟩ := runTimed_winning C p g r l b false
  refine ⟨sigma, fun j _ => hlegal j, ?_⟩
  intro rho hr
  have hstart : Region (OriginLabelledSchedule.runTimed C p g r l b).1 false (rho 0) := by
    simpa only [hr.1] using hi
  exact PhaseWinning.eventuallyFor_false_not_even _ rho
    (hwin rho ((OriginAttractorStrategies.follows_reject_iff C p b sigma rho).mpr hr.2) hstart)

theorem label_true_iff_wins (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices)
    (l : IndexedAdjacency.Prices) (b : OriginSolverData.Bundle C p E letter)
    (i : Fin b.game.values.graph.vertexCount) :
    PhaseLabels.read (OriginLabelledSchedule.runTimed C p g r l b).1.labels i = some true ↔
      WinningRegionAcc (ConstructedWeakGame.game C p b.game) i := by
  constructor
  · exact label_true_wins C p g r l b i
  · intro hi
    obtain ⟨q, hq⟩ := OriginLabelledSchedule.runTimed_all_assigned C p g r l b i
    cases q with
    | false => exact (winningRegions_disjoint _ i ⟨hi, label_false_wins C p g r l b i hq⟩).elim
    | true => exact hq

theorem label_false_iff_wins (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices)
    (l : IndexedAdjacency.Prices) (b : OriginSolverData.Bundle C p E letter)
    (i : Fin b.game.values.graph.vertexCount) :
    PhaseLabels.read (OriginLabelledSchedule.runTimed C p g r l b).1.labels i = some false ↔
      WinningRegionRej (ConstructedWeakGame.game C p b.game) i := by
  constructor
  · exact label_false_wins C p g r l b i
  · intro hi
    obtain ⟨q, hq⟩ := OriginLabelledSchedule.runTimed_all_assigned C p g r l b i
    cases q with
    | false => exact hq
    | true => exact (winningRegions_disjoint _ i ⟨label_true_wins C p g r l b i hq, hi⟩).elim

theorem compiled_initial_label_iff_models (g : PriorityBuckets.Prices) (r :
    CounterPropagation.Prices)
    (l : IndexedAdjacency.Prices) (f : Input P (CoalitionCode Agt))
    (b : OriginSolverData.Bundle C (compileInput f) E letter)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a) :
    PhaseLabels.read (OriginLabelledSchedule.runTimed C (compileInput f) g r l b).1.labels
      (ConstructedWeakGame.initial C (compileInput f) b.game) = some true ↔
        models C C.s0 (inputMeaning decodeCoal f) :=
  (label_true_iff_wins C (compileInput f) g r l b _).trans
    (ConstructedWeakGame.compiled_initial_win_iff_models C f b.game hletter)

theorem prepared_initial_label_iff_models (c : OriginEdgeTargets.Prices) (a :
    IndexedAdjacency.Prices)
    (m : IndexedProgram.ArrayPrices) (copyCell : Nat) (pred deg : IndexedAdjacency.Prices)
    (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices) (l : IndexedAdjacency.Prices)
    (f : Input P (CoalitionCode Agt)) (E : Listing C) (letter : Fin n → P → Bool)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a) :
    let b := (OriginSolverData.prepareTimed C (compileInput f) c a m copyCell pred deg E letter).1
    PhaseLabels.read (OriginLabelledSchedule.runTimed C (compileInput f) g r l b).1.labels
      (ConstructedWeakGame.initial C (compileInput f) b.game) = some true ↔
        models C C.s0 (inputMeaning decodeCoal f) :=
  compiled_initial_label_iff_models C g r l f
    (OriginSolverData.prepareTimed C (compileInput f) c a m copyCell pred deg E letter).1 hletter

end ATLWeakGames.OriginWinning
