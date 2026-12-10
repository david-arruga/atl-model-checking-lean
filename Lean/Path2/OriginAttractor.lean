import Path2.SeededPropagation
import Path2.OriginPropagation

/-! Exact least-fixed-point attractors for either player of the actual
constructed game. This includes marked-queue allocation, supplied seed requests
and exhaustive propagation. Priority selection, weak-game scheduling, strategy
extraction and total weak winning decisions remain separate obligations. -/
namespace Path2.OriginAttractor

open ATLExecutable ACGFiniteEnumeration ACGFiniteMoveVolume

variable {P Agt : Type} {n : Nat}
variable (C : CGS P Agt (Fin n)) (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt]
variable {E : Listing C} {letter : Fin n → P → Bool}

def runTimed (c : CounterPropagation.Prices) (player : Bool)
    (b : OriginSolverData.Bundle C p E letter) (seeds : List (Fin b.game.values.graph.vertexCount)) :
    OriginPropagation.Ready C p b × Nat :=
  let r := SeededPropagation.runTimed c (OriginPropagation.owner C p b) player
    b.data.predecessors b.bounded_ok b.data.degrees seeds
  (⟨r.1, SeededPropagation.runTimed_invariant c (OriginPropagation.owner C p b) player
      b.game.values.graph.rows b.data.predecessors b.bounded_ok b.multiplicity_ok
      b.data.degrees b.degree_ok seeds⟩, r.2 + 1)

theorem runTimed_exhausted (c : CounterPropagation.Prices) (player : Bool)
    (b : OriginSolverData.Bundle C p E letter) (seeds : List (Fin b.game.values.graph.vertexCount)) :
    (runTimed C p c player b seeds).1.state.queue.cursor =
      (runTimed C p c player b seeds).1.state.queue.items.size :=
  SeededPropagation.runTimed_exhausted c (OriginPropagation.owner C p b) player
    b.data.predecessors b.bounded_ok b.data.degrees seeds

theorem runTimed_region_iff (c : CounterPropagation.Prices) (player : Bool)
    (b : OriginSolverData.Bundle C p E letter) (seeds : List (Fin b.game.values.graph.vertexCount))
    (i : Fin b.game.values.graph.vertexCount) :
    i ∈ (runTimed C p c player b seeds).1.state.queue.items.toList ↔
      AttractorClosure.Region (ConstructedWeakGame.game C p b.game).arena.E
        (OriginPropagation.owner C p b) player seeds i :=
  SeededPropagation.runTimed_region_iff c (OriginPropagation.owner C p b) player
    b.game.values.graph.rows b.data.predecessors (OriginSolverData.rows_bounded C p b.game)
    b.bounded_ok b.multiplicity_ok b.game.total_ok b.data.degrees b.degree_ok seeds i

theorem runTimed_mark_iff (c : CounterPropagation.Prices) (player : Bool)
    (b : OriginSolverData.Bundle C p E letter) (seeds : List (Fin b.game.values.graph.vertexCount))
    (i : Fin b.game.values.graph.vertexCount) :
    (SeededPropagation.markedTimed c.queue (runTimed C p c player b seeds).1.state i).1 = true ↔
      AttractorClosure.Region (ConstructedWeakGame.game C p b.game).arena.E
        (OriginPropagation.owner C p b) player seeds i :=
  (SeededPropagation.markedTimed_iff _ _ _).trans (runTimed_region_iff C p c player b seeds i)

theorem owner_accept_iff (b : OriginSolverData.Bundle C p E letter)
    (i : Fin b.game.values.graph.vertexCount) :
    OriginPropagation.owner C p b i = true ↔ (ConstructedWeakGame.game C p b.game).arena.V_acc i := Iff.rfl

theorem owner_reject_iff (b : OriginSolverData.Bundle C p E letter)
    (i : Fin b.game.values.graph.vertexCount) :
    OriginPropagation.owner C p b i = false ↔ (ConstructedWeakGame.game C p b.game).arena.V_rej i := Iff.rfl

def vertexUnit (c : CounterPropagation.Prices) : Nat :=
  c.queue.initCell + c.queue.reserveCell + CounterPropagation.vertexUnit c

theorem runTimed_cost (c : CounterPropagation.Prices) (player : Bool)
    (b : OriginSolverData.Bundle C p E letter) (seeds : List (Fin b.game.values.graph.vertexCount)) :
    (runTimed C p c player b seeds).2 ≤ WorkQueue.popUnit c.queue + 10 +
      vertexUnit c * b.game.values.graph.vertexCount +
      CounterPropagation.arcUnit c * IndexedRowMass.mass b.data.predecessors +
      (WorkQueue.requestUnit c.queue + 3) * seeds.length := by
  have h := SeededPropagation.runTimed_cost c (OriginPropagation.owner C p b) player
    b.data.predecessors b.bounded_ok b.data.degrees seeds
  change _ + 1 ≤ _
  unfold vertexUnit
  omega

theorem compiled_runTimed_linear (c : OriginEdgeTargets.Prices) (a : IndexedAdjacency.Prices)
    (m : IndexedProgram.ArrayPrices) (copyCell : Nat) (pred deg : IndexedAdjacency.Prices)
    (r : CounterPropagation.Prices) (player : Bool) (f : Input P (CoalitionCode Agt))
    (E : Listing C) (letter : Fin n → P → Bool)
    (seeds : List (Fin (OriginSolverData.prepareTimed C (compileInput f) c a m copyCell pred deg E letter).1.game.values.graph.vertexCount)) :
    (runTimed C (compileInput f) r player
      (OriginSolverData.prepareTimed C (compileInput f) c a m copyCell pred deg E letter).1 seeds).2 ≤
      WorkQueue.popUnit r.queue + 10 + 2 * vertexUnit r + 4 * CounterPropagation.arcUnit r +
      (92 * vertexUnit r + 440 * CounterPropagation.arcUnit r) * inputNodeCount f * moveVolume C E +
      (WorkQueue.requestUnit r.queue + 3) * seeds.length := by
  have h := runTimed_cost C (compileInput f) r player
    (OriginSolverData.prepareTimed C (compileInput f) c a m copyCell pred deg E letter).1 seeds
  rw [OriginPropagation.prepared_pred_mass] at h
  have hv := CanonicalConstruction.verticesTimed_length C (compileInput f)
    c.preparation.vertices E letter
  rw [CanonicalConstruction.verticesTimed_value, ACGFiniteEnumerationSize.programStateList_length] at hv
  have hq := compileInput_linear_states f
  have hvq := Nat.mul_le_mul_right (moveVolume C E) (Nat.mul_le_mul_left 23 hq)
  have hv' : (OriginCanonical.vertices C (compileInput f) E letter).length ≤
      92 * inputNodeCount f * moveVolume C E + 2 := by nlinarith
  have hvc : (OriginSolverData.prepareTimed C (compileInput f) c a m copyCell pred deg E letter).1.game.values.graph.vertexCount =
      (OriginCanonical.vertices C (compileInput f) E letter).length :=
    OriginAdjacency.prepareTimed_vertexCount C (compileInput f) c a E letter
  have hvb : (OriginSolverData.prepareTimed C (compileInput f) c a m copyCell pred deg E letter).1.game.values.graph.vertexCount ≤
      92 * inputNodeCount f * moveVolume C E + 2 := by
    rw [hvc]
    exact hv'
  have hvm := Nat.mul_le_mul_left (vertexUnit r) hvb
  have hem := Nat.mul_le_mul_left (CounterPropagation.arcUnit r)
    (OriginAdjacency.compiled_edges_length_le C c f E letter)
  nlinarith

end Path2.OriginAttractor
