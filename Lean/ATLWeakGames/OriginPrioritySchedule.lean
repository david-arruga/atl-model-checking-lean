import ATLWeakGames.ScheduledPropagation
import ATLWeakGames.OriginPersistentAttractor

/-!
# Processing priority levels

The metadata determines a descending schedule of priority buckets. Queue marks record
which vertices have been removed from the active game.
-/
namespace ATLWeakGames.OriginPrioritySchedule

open ATLExecutable ACGFiniteEnumeration ACGFiniteMoveVolume

variable {P Agt : Type} {n : Nat}
variable (C : CGS P Agt (Fin n)) (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt]
variable {E : Listing C} {letter : Fin n → P → Bool}

def bucketCount (b : OriginSolverData.Bundle C p E letter) : Nat := 2 * b.game.cap + 4

def colour (b : OriginSolverData.Bundle C p E letter)
    (i : Fin b.game.values.graph.vertexCount) : Fin (bucketCount C p b) :=
  ⟨(OriginMetadata.read C p b.game.values i).colour, by
    have h := OriginMetadata.read_priority_bound C p b.game.values i
    unfold bucketCount
    omega⟩

def prices (a : IndexedAdjacency.Prices) (metadataRead : Nat) : PriorityBuckets.Prices :=
  ⟨a, metadataRead + 1⟩

def scheduleTimed (g : PriorityBuckets.Prices) (b : OriginSolverData.Bundle C p E letter) :
    List (Bool × List (Fin b.game.values.graph.vertexCount)) × Nat :=
  PrioritySchedule.prepareTimed g (colour C p b)

theorem scheduleTimed_length (g : PriorityBuckets.Prices) (b :
    OriginSolverData.Bundle C p E letter) :
    (scheduleTimed C p g b).1.length = bucketCount C p b :=
  PrioritySchedule.prepareTimed_length _ _

theorem scheduleTimed_seedCount (g : PriorityBuckets.Prices) (b :
    OriginSolverData.Bundle C p E letter) :
    PersistentAttractor.seedCount (scheduleTimed C p g b).1 = b.game.values.graph.vertexCount :=
  PrioritySchedule.prepareTimed_seedCount _ _

theorem scheduleTimed_ordered (g : PriorityBuckets.Prices) (b :
    OriginSolverData.Bundle C p E letter) :
    PrioritySchedule.Ordered (fun i => (OriginMetadata.read C p b.game.values i).colour)
      (bucketCount C p b) (scheduleTimed C p g b).1 :=
  PrioritySchedule.prepareTimed_ordered g (colour C p b)

theorem scheduleTimed_cost (g : PriorityBuckets.Prices) (b : OriginSolverData.Bundle C p E letter) :
    (scheduleTimed C p g b).2 = 4 + PrioritySchedule.bucketUnit g * bucketCount C p b +
      PrioritySchedule.vertexUnit g * b.game.values.graph.vertexCount :=
  PrioritySchedule.prepareTimed_cost _ _

def runTimed (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices)
    (b : OriginSolverData.Bundle C p E letter) : OriginPersistentAttractor.Ready C p b × Nat :=
  let qs := scheduleTimed C p g b
  let result := OriginPersistentAttractor.runScheduleTimed C p r b qs.1
  (result.1, qs.2 + result.2 + 1)

theorem runTimed_boundary (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices)
    (b : OriginSolverData.Bundle C p E letter) :
    PersistentAttractor.Boundary b.game.values.graph.rows (runTimed C p g r b).1.state :=
  (runTimed C p g r b).1.correct

theorem runTimed_all_marked (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices)
    (b : OriginSolverData.Bundle C p E letter) (i : Fin b.game.values.graph.vertexCount) :
    (SeededPropagation.markedTimed r.queue (runTimed C p g r b).1.state i).1 = true := by
  apply (SeededPropagation.markedTimed_iff _ _ _).mpr
  exact ScheduledPropagation.generated_exhaustive g r (OriginPropagation.owner C p b)
    b.data.predecessors b.bounded_ok (colour C p b)
    (OriginPropagation.initTimed C p r.queue b).1.state i

def vertexUnit (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices) : Nat :=
  PrioritySchedule.vertexUnit g + OriginAttractor.vertexUnit r + WorkQueue.requestUnit r.queue + 3

def bucketUnit (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices) : Nat :=
  PrioritySchedule.bucketUnit g + WorkQueue.popUnit r.queue + 8

theorem runTimed_cost (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices)
    (b : OriginSolverData.Bundle C p E letter) :
    (runTimed C p g r b).2 ≤ 11 + vertexUnit g r * b.game.values.graph.vertexCount +
      CounterPropagation.arcUnit r * IndexedRowMass.mass b.data.predecessors +
      bucketUnit g r * bucketCount C p b := by
  have h := OriginPersistentAttractor.runScheduleTimed_cost C p r b (scheduleTimed C p g b).1
  rw [scheduleTimed_length, scheduleTimed_seedCount] at h
  simp only [Nat.add_mul] at h
  simp only [runTimed, scheduleTimed_cost, vertexUnit, bucketUnit, Nat.add_mul]
  omega

theorem compiled_bucketCount_bound (c : OriginEdgeTargets.Prices) (a : IndexedAdjacency.Prices)
    (m : IndexedProgram.ArrayPrices) (copyCell : Nat) (pred deg : IndexedAdjacency.Prices)
    (f : Input P (CoalitionCode Agt)) (E : Listing C) (letter : Fin n → P → Bool) :
    bucketCount C (compileInput f)
      (OriginSolverData.prepareTimed C (compileInput f) c a m copyCell pred deg E letter).1 ≤
        2 * inputNodeCount f + 6 := by
  have h := CappedOrigin.compiled_cap_bound C c a m copyCell f E letter
  change 2 * (CappedOrigin.prepareTimed C (compileInput f) c a m copyCell E letter).1.cap + 4 ≤ _
  omega

theorem compiled_runTimed_linear (c : OriginEdgeTargets.Prices) (a : IndexedAdjacency.Prices)
    (m : IndexedProgram.ArrayPrices) (copyCell : Nat) (pred deg : IndexedAdjacency.Prices)
    (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices)
    (f : Input P (CoalitionCode Agt)) (E : Listing C) (letter : Fin n → P → Bool) :
    (runTimed C (compileInput f) g r
      (OriginSolverData.prepareTimed C (compileInput f) c a m copyCell pred deg E letter).1).2 ≤
      11 + 2 * vertexUnit g r + 4 * CounterPropagation.arcUnit r + 6 * bucketUnit g r +
        (92 * vertexUnit g r + 440 * CounterPropagation.arcUnit r + 2 * bucketUnit g r) *
          inputNodeCount f * moveVolume C E := by
  have h := runTimed_cost C (compileInput f) g r
    (OriginSolverData.prepareTimed C (compileInput f) c a m copyCell pred deg E letter).1
  rw [OriginPropagation.prepared_pred_mass] at h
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
  have hvm := Nat.mul_le_mul_left (vertexUnit g r) hvb
  have hem := Nat.mul_le_mul_left (CounterPropagation.arcUnit r)
    (OriginAdjacency.compiled_edges_length_le C c f E letter)
  have hb := compiled_bucketCount_bound C c a m copyCell pred deg f E letter
  have hT := OriginOccurrenceIndex.one_le_moveVolume C E
  have hNT := Nat.mul_le_mul_left (inputNodeCount f) hT
  have hbm := Nat.mul_le_mul_left (bucketUnit g r) hb
  have hbmT := Nat.mul_le_mul_left (2 * bucketUnit g r) hNT
  nlinarith

theorem runTimed_unit_cost (b : OriginSolverData.Bundle C p E letter) :
    (runTimed C p (prices ⟨1, 1, 1⟩ 1)
      (OriginPropagation.prices ⟨1, 1, 1, 1, 1⟩ ⟨1, 1, 1⟩ 1 1) b).2 ≤
      11 + 48 * b.game.values.graph.vertexCount + 27 * IndexedRowMass.mass b.data.predecessors +
        25 * bucketCount C p b :=
  runTimed_cost C p _ _ b

theorem compiled_runTimed_unit_linear (c : OriginEdgeTargets.Prices) (a : IndexedAdjacency.Prices)
    (m : IndexedProgram.ArrayPrices) (copyCell : Nat) (pred deg : IndexedAdjacency.Prices)
    (f : Input P (CoalitionCode Agt)) (E : Listing C) (letter : Fin n → P → Bool) :
    (runTimed C (compileInput f) (prices ⟨1, 1, 1⟩ 1)
      (OriginPropagation.prices ⟨1, 1, 1, 1, 1⟩ ⟨1, 1, 1⟩ 1 1)
      (OriginSolverData.prepareTimed C (compileInput f) c a m copyCell pred deg E letter).1).2 ≤
      365 + 16346 * inputNodeCount f * moveVolume C E :=
  compiled_runTimed_linear C c a m copyCell pred deg _ _ f E letter

end ATLWeakGames.OriginPrioritySchedule
