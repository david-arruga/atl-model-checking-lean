import Path2.OriginWinning

/-! Executable initial-state Boolean after labelled solving. The source counter
includes initial lookup, label query and four wrapper/default operations.
Constructing the supplied bundle and preparing the input are separate. -/
namespace Path2.OriginDecision

open ATLExecutable ACGFiniteEnumeration ACGFiniteMoveVolume

theorem option_true_iff (value : Option Bool) : value.getD false = true ↔ value = some true := by
  cases value with
  | none => simp
  | some value => cases value <;> simp

variable {P Agt : Type} {n : Nat}
variable (C : CGS P Agt (Fin n)) (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt]
variable {E : Listing C} {letter : Fin n → P → Bool}

def runTimed (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices)
    (l : IndexedAdjacency.Prices) (d : PositionDirectory.Prices)
    (b : OriginSolverData.Bundle C p E letter) : Bool × Nat :=
  let s := OriginLabelledSchedule.runTimed C p g r l b
  let i := ConstructedWeakGame.initialTimed C p d b.game
  let q := PhaseLabels.queryTimed l s.1.labels i.1
  (q.1.getD false, s.2 + i.2 + q.2 + 4)

theorem runTimed_value (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices)
    (l : IndexedAdjacency.Prices) (d : PositionDirectory.Prices)
    (b : OriginSolverData.Bundle C p E letter) :
    (runTimed C p g r l d b).1 =
      (PhaseLabels.read (OriginLabelledSchedule.runTimed C p g r l b).1.labels
        (ConstructedWeakGame.initial C p b.game)).getD false := rfl

theorem runTimed_true_iff_wins (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices)
    (l : IndexedAdjacency.Prices) (d : PositionDirectory.Prices)
    (b : OriginSolverData.Bundle C p E letter) :
    (runTimed C p g r l d b).1 = true ↔
      WinningRegionAcc (ConstructedWeakGame.game C p b.game) (ConstructedWeakGame.initial C p b.game) := by
  rw [runTimed_value, option_true_iff, OriginWinning.label_true_iff_wins]

theorem compiled_runTimed_iff_models (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices)
    (l : IndexedAdjacency.Prices) (d : PositionDirectory.Prices) (f : Input P (CoalitionCode Agt))
    (b : OriginSolverData.Bundle C (compileInput f) E letter)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a) :
    (runTimed C (compileInput f) g r l d b).1 = true ↔ models C C.s0 (inputMeaning decodeCoal f) :=
  (runTimed_true_iff_wins C (compileInput f) g r l d b).trans
    (ConstructedWeakGame.compiled_initial_win_iff_models C f b.game hletter)

theorem prepared_runTimed_iff_models (c : OriginEdgeTargets.Prices) (a : IndexedAdjacency.Prices)
    (m : IndexedProgram.ArrayPrices) (copyCell : Nat) (pred deg : IndexedAdjacency.Prices)
    (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices) (l : IndexedAdjacency.Prices)
    (d : PositionDirectory.Prices) (f : Input P (CoalitionCode Agt))
    (E : Listing C) (letter : Fin n → P → Bool)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a) :
    (runTimed C (compileInput f) g r l d
      (OriginSolverData.prepareTimed C (compileInput f) c a m copyCell pred deg E letter).1).1 = true ↔
        models C C.s0 (inputMeaning decodeCoal f) :=
  compiled_runTimed_iff_models C g r l d f
    (OriginSolverData.prepareTimed C (compileInput f) c a m copyCell pred deg E letter).1 hletter

theorem runTimed_cost (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices)
    (l : IndexedAdjacency.Prices) (d : PositionDirectory.Prices)
    (b : OriginSolverData.Bundle C p E letter) :
    (runTimed C p g r l d b).2 = (OriginLabelledSchedule.runTimed C p g r l b).2 +
      d.key + d.read + l.read + 14 := by
  simp only [runTimed, ConstructedWeakGame.initialTimed_cost, PhaseLabels.queryTimed_cost]
  omega

theorem runTimed_unit_cost (b : OriginSolverData.Bundle C p E letter) :
    (runTimed C p (OriginPrioritySchedule.prices ⟨1, 1, 1⟩ 1)
      (OriginPropagation.prices ⟨1, 1, 1, 1, 1⟩ ⟨1, 1, 1⟩ 1 1) ⟨1, 1, 1⟩ ⟨1, 1, 1, 1⟩ b).2 ≤
      31 + 53 * b.game.values.graph.vertexCount + 27 * IndexedRowMass.mass b.data.predecessors +
        25 * OriginPrioritySchedule.bucketCount C p b := by
  have hc := runTimed_cost C p (OriginPrioritySchedule.prices ⟨1, 1, 1⟩ 1)
    (OriginPropagation.prices ⟨1, 1, 1, 1, 1⟩ ⟨1, 1, 1⟩ 1 1) ⟨1, 1, 1⟩ ⟨1, 1, 1, 1⟩ b
  have h := OriginLabelledSchedule.runTimed_unit_cost C p b
  dsimp only at hc
  omega

theorem compiled_runTimed_unit_linear (c : OriginEdgeTargets.Prices) (a : IndexedAdjacency.Prices)
    (m : IndexedProgram.ArrayPrices) (copyCell : Nat) (pred deg : IndexedAdjacency.Prices)
    (f : Input P (CoalitionCode Agt)) (E : Listing C) (letter : Fin n → P → Bool) :
    (runTimed C (compileInput f) (OriginPrioritySchedule.prices ⟨1, 1, 1⟩ 1)
      (OriginPropagation.prices ⟨1, 1, 1, 1, 1⟩ ⟨1, 1, 1⟩ 1 1) ⟨1, 1, 1⟩ ⟨1, 1, 1, 1⟩
      (OriginSolverData.prepareTimed C (compileInput f) c a m copyCell pred deg E letter).1).2 ≤
        395 + 16806 * inputNodeCount f * moveVolume C E := by
  have hc := runTimed_cost C (compileInput f) (OriginPrioritySchedule.prices ⟨1, 1, 1⟩ 1)
    (OriginPropagation.prices ⟨1, 1, 1, 1, 1⟩ ⟨1, 1, 1⟩ 1 1) ⟨1, 1, 1⟩ ⟨1, 1, 1, 1⟩
    (OriginSolverData.prepareTimed C (compileInput f) c a m copyCell pred deg E letter).1
  have h := OriginLabelledSchedule.compiled_runTimed_unit_linear C c a m copyCell pred deg f E letter
  dsimp only at hc
  omega

end Path2.OriginDecision
