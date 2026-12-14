import ATLWeakGames.LabelledAttractor
import ATLWeakGames.OriginPrioritySchedule

/-!
# Player labels for the priority schedule

The generated schedule assigns each processed vertex to its phase player. Coverage and the
work bound follow from the shared propagation state.
-/
namespace ATLWeakGames.OriginLabelledSchedule

open ATLExecutable ACGFiniteEnumeration ACGFiniteMoveVolume

variable {P Agt : Type} {n : Nat}
variable (C : CGS P Agt (Fin n)) (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt]
variable {E : Listing C} {letter : Fin n → P → Bool}

theorem initial_assigned (r : CounterPropagation.Prices) (l : IndexedAdjacency.Prices)
    (b : OriginSolverData.Bundle C p E letter) :
    LabelledPropagation.Assigned
      (⟨(OriginPropagation.initTimed C p r.queue b).1.state,
        (PhaseLabels.emptyTimed l b.game.values.graph.vertexCount).1⟩ :
          LabelledPropagation.State _) := by
  intro i
  simp [PhaseLabels.read_empty, OriginPropagation.initTimed, WorkQueue.emptyTimed, WorkQueue.done]

def runTimed (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices)
    (l : IndexedAdjacency.Prices) (b : OriginSolverData.Bundle C p E letter) :
    LabelledPropagation.State b.game.values.graph.vertexCount × Nat :=
  let qs := OriginPrioritySchedule.scheduleTimed C p g b
  let s := OriginPropagation.initTimed C p r.queue b
  let labels := PhaseLabels.emptyTimed l b.game.values.graph.vertexCount
  let t := LabelledAttractor.phasesTimed r l (OriginPropagation.owner C p b)
    b.data.predecessors b.bounded_ok qs.1 ⟨s.1.state, labels.1⟩
  (t.1, qs.2 + s.2 + labels.2 + t.2 + 3)

theorem runTimed_core (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices)
    (l : IndexedAdjacency.Prices) (b : OriginSolverData.Bundle C p E letter) :
    (runTimed C p g r l b).1.core = (OriginPrioritySchedule.runTimed C p g r b).1.state := by
  simp only [runTimed, LabelledAttractor.phasesTimed_core,
    OriginPrioritySchedule.runTimed, OriginPersistentAttractor.runScheduleTimed]

theorem runTimed_boundary (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices)
    (l : IndexedAdjacency.Prices) (b : OriginSolverData.Bundle C p E letter) :
    PersistentAttractor.Boundary b.game.values.graph.rows (runTimed C p g r l b).1.core := by
  rw [runTimed_core]
  exact OriginPrioritySchedule.runTimed_boundary C p g r b

theorem runTimed_assigned (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices)
    (l : IndexedAdjacency.Prices) (b : OriginSolverData.Bundle C p E letter) :
    LabelledPropagation.Assigned (runTimed C p g r l b).1 :=
  LabelledAttractor.phasesTimed_assigned r l (OriginPropagation.owner C p b)
    b.data.predecessors b.bounded_ok (OriginPrioritySchedule.scheduleTimed C p g b).1
    ⟨(OriginPropagation.initTimed C p r.queue b).1.state,
      (PhaseLabels.emptyTimed l b.game.values.graph.vertexCount).1⟩ (initial_assigned C p r l b)

theorem runTimed_all_assigned (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices)
    (l : IndexedAdjacency.Prices) (b : OriginSolverData.Bundle C p E letter)
    (i : Fin b.game.values.graph.vertexCount) :
    ∃ player, PhaseLabels.read (runTimed C p g r l b).1.labels i = some player := by
  apply (runTimed_assigned C p g r l b i).mpr
  rw [PropagationMembership.done_eq_items _ (runTimed_boundary C p g r l b).2.1, runTimed_core]
  exact (SeededPropagation.markedTimed_iff _ _ _).mp
    (OriginPrioritySchedule.runTimed_all_marked C p g r b i)

theorem query_after_run_some (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices)
    (l : IndexedAdjacency.Prices) (b : OriginSolverData.Bundle C p E letter)
    (i : Fin b.game.values.graph.vertexCount) :
    ∃ player, (PhaseLabels.queryTimed l (runTimed C p g r l b).1.labels i).1 = some player :=
  runTimed_all_assigned C p g r l b i

theorem runTimed_cost_difference (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices)
    (l : IndexedAdjacency.Prices) (b : OriginSolverData.Bundle C p E letter) :
    (runTimed C p g r l b).2 = (OriginPrioritySchedule.runTimed C p g r b).2 + 3 +
      l.initCell * b.game.values.graph.vertexCount +
      LabelledPropagation.writeUnit l * (runTimed C p g r l b).1.core.queue.cursor := by
  have h := LabelledAttractor.phasesTimed_cost_difference r l (OriginPropagation.owner C p b)
    b.data.predecessors b.bounded_ok (OriginPrioritySchedule.scheduleTimed C p g b).1
    (⟨(OriginPropagation.initTimed C p r.queue b).1.state,
      (PhaseLabels.emptyTimed l b.game.values.graph.vertexCount).1⟩ : LabelledPropagation.State _)
  have hz : (OriginPropagation.initTimed C p r.queue b).1.state.queue.cursor = 0 := rfl
  simp only [hz, Nat.sub_zero] at h
  simp only [runTimed, OriginPrioritySchedule.runTimed, OriginPersistentAttractor.runScheduleTimed,
    PhaseLabels.emptyTimed_cost]
  omega

def labelUnit (l : IndexedAdjacency.Prices) : Nat := l.initCell + LabelledPropagation.writeUnit l

def vertexUnit (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices)
    (l : IndexedAdjacency.Prices) : Nat := OriginPrioritySchedule.vertexUnit g r + labelUnit l

theorem runTimed_additional (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices)
    (l : IndexedAdjacency.Prices) (b : OriginSolverData.Bundle C p E letter) :
    (runTimed C p g r l b).2 ≤ (OriginPrioritySchedule.runTimed C p g r b).2 + 3 +
      labelUnit l * b.game.values.graph.vertexCount := by
  have h := runTimed_cost_difference C p g r l b
  have hc := Nat.mul_le_mul_left (LabelledPropagation.writeUnit l)
    (WorkQueue.cursor_le (runTimed C p g r l b).1.core.queue)
  simp only [labelUnit, Nat.add_mul]
  omega

theorem runTimed_cost (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices)
    (l : IndexedAdjacency.Prices) (b : OriginSolverData.Bundle C p E letter) :
    (runTimed C p g r l b).2 ≤ 14 + vertexUnit g r l * b.game.values.graph.vertexCount +
      CounterPropagation.arcUnit r * IndexedRowMass.mass b.data.predecessors +
      OriginPrioritySchedule.bucketUnit g r * OriginPrioritySchedule.bucketCount C p b := by
  have h := runTimed_additional C p g r l b
  have hb := OriginPrioritySchedule.runTimed_cost C p g r b
  simp only [vertexUnit, Nat.add_mul]
  omega

theorem compiled_runTimed_linear (c : OriginEdgeTargets.Prices) (a : IndexedAdjacency.Prices)
    (m : IndexedProgram.ArrayPrices) (copyCell : Nat) (pred deg : IndexedAdjacency.Prices)
    (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices) (l : IndexedAdjacency.Prices)
    (f : Input P (CoalitionCode Agt)) (E : Listing C) (letter : Fin n → P → Bool) :
    (runTimed C (compileInput f) g r l
      (OriginSolverData.prepareTimed C (compileInput f) c a m copyCell pred deg E letter).1).2 ≤
      14 + 2 * vertexUnit g r l + 4 * CounterPropagation.arcUnit r +
        6 * OriginPrioritySchedule.bucketUnit g r +
        (92 * vertexUnit g r l + 440 * CounterPropagation.arcUnit r +
          2 * OriginPrioritySchedule.bucketUnit g r) * inputNodeCount f * moveVolume C E := by
  have h := runTimed_additional C (compileInput f) g r l
    (OriginSolverData.prepareTimed C (compileInput f) c a m copyCell pred deg E letter).1
  have hb := OriginPrioritySchedule.compiled_runTimed_linear C c a m copyCell
    pred deg g r f E letter
  have hv := CanonicalConstruction.verticesTimed_length C (compileInput f)
    c.preparation.vertices E letter
  rw [CanonicalConstruction.verticesTimed_value,
    ACGFiniteEnumerationSize.programStateList_length] at hv
  have hq := compileInput_linear_states f
  have hvq := Nat.mul_le_mul_right (moveVolume C E) (Nat.mul_le_mul_left 23 hq)
  have hv' : (OriginCanonical.vertices C (compileInput f) E letter).length ≤
      92 * inputNodeCount f * moveVolume C E + 2 := by nlinarith
  have hvc : (OriginSolverData.prepareTimed C (compileInput f) c a m copyCell
    pred deg E letter).1.game.values.graph.vertexCount =
      (OriginCanonical.vertices C (compileInput f) E letter).length :=
    OriginAdjacency.prepareTimed_vertexCount C (compileInput f) c a E letter
  have hvb : (OriginSolverData.prepareTimed C (compileInput f) c a m copyCell
    pred deg E letter).1.game.values.graph.vertexCount ≤
      92 * inputNodeCount f * moveVolume C E + 2 := by
    rw [hvc]
    exact hv'
  have hvm := Nat.mul_le_mul_left (labelUnit l) hvb
  unfold vertexUnit
  nlinarith

theorem runTimed_unit_cost (b : OriginSolverData.Bundle C p E letter) :
    (runTimed C p (OriginPrioritySchedule.prices ⟨1, 1, 1⟩ 1)
      (OriginPropagation.prices ⟨1, 1, 1, 1, 1⟩ ⟨1, 1, 1⟩ 1 1) ⟨1, 1, 1⟩ b).2 ≤
      14 + 53 * b.game.values.graph.vertexCount + 27 * IndexedRowMass.mass b.data.predecessors +
        25 * OriginPrioritySchedule.bucketCount C p b :=
  runTimed_cost C p _ _ _ b

theorem compiled_runTimed_unit_linear (c : OriginEdgeTargets.Prices) (a : IndexedAdjacency.Prices)
    (m : IndexedProgram.ArrayPrices) (copyCell : Nat) (pred deg : IndexedAdjacency.Prices)
    (f : Input P (CoalitionCode Agt)) (E : Listing C) (letter : Fin n → P → Bool) :
    (runTimed C (compileInput f) (OriginPrioritySchedule.prices ⟨1, 1, 1⟩ 1)
      (OriginPropagation.prices ⟨1, 1, 1, 1, 1⟩ ⟨1, 1, 1⟩ 1 1) ⟨1, 1, 1⟩
      (OriginSolverData.prepareTimed C (compileInput f) c a m copyCell pred deg E letter).1).2 ≤
      378 + 16806 * inputNodeCount f * moveVolume C E :=
  compiled_runTimed_linear C c a m copyCell pred deg _ _ _ f E letter

end ATLWeakGames.OriginLabelledSchedule
