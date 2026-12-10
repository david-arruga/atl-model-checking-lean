import Path2.CounterPropagation
import Path2.PredecessorMass
import Path2.OriginSolverData

/-! Use the actual prepared game arrays for one chosen-player propagation
phase. Seed selection, phase scheduling, attractor correctness and weak-game
winning decisions remain separate obligations. The bounded run here exhausts
its queue and preserves exact residual counters. -/
namespace Path2.OriginPropagation

open ATLExecutable ACGFiniteEnumeration ACGFiniteMoveVolume IndexedSolverData

variable {P Agt : Type} {n : Nat}
variable (C : CGS P Agt (Fin n)) (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt]
variable {E : Listing C} {letter : Fin n → P → Bool}

structure Ready (b : OriginSolverData.Bundle C p E letter) where
  state : CounterPropagation.State b.game.values.graph.vertexCount
  correct : CounterPropagation.Invariant b.game.values.graph.rows state

def prices (q : WorkQueue.Prices) (d : IndexedAdjacency.Prices)
    (metadataRead rowRead : Nat) : CounterPropagation.Prices :=
  ⟨q, d, metadataRead + 1, rowRead + 1⟩

def owner (b : OriginSolverData.Bundle C p E letter)
    (i : Fin b.game.values.graph.vertexCount) : Bool :=
  (OriginMetadata.read C p b.game.values i).owner

def initTimed (q : WorkQueue.Prices) (b : OriginSolverData.Bundle C p E letter) : Ready C p b × Nat :=
  let r := WorkQueue.emptyTimed q b.game.values.graph.vertexCount
  (⟨⟨r.1, b.data.degrees⟩, by
      intro i
      simp only [r, WorkQueue.emptyTimed_done, List.map_nil, RemainingCounters.remaining_nil]
      exact b.degree_ok i⟩, r.2 + 1)

theorem initTimed_cost (q : WorkQueue.Prices) (b : OriginSolverData.Bundle C p E letter) :
    (initTimed C p q b).2 = 4 + (q.initCell + q.reserveCell) * b.game.values.graph.vertexCount := by
  simp only [initTimed, WorkQueue.emptyTimed_cost]
  omega

def seedTimed (q : WorkQueue.Prices) (b : OriginSolverData.Bundle C p E letter)
    (s : Ready C p b) (i : Fin b.game.values.graph.vertexCount) : Ready C p b × Nat :=
  let r := WorkQueue.requestTimed q s.state.queue i
  (⟨⟨r.1, s.state.counts⟩, by
      intro j
      simpa only [r, WorkQueue.requestTimed_done] using s.correct j⟩, r.2 + 1)

theorem seedTimed_cost (q : WorkQueue.Prices) (b : OriginSolverData.Bundle C p E letter)
    (s : Ready C p b) (i : Fin b.game.values.graph.vertexCount) :
    (seedTimed C p q b s i).2 ≤ WorkQueue.requestUnit q + 1 := by
  exact Nat.add_le_add_right (WorkQueue.requestTimed_cost q s.state.queue i) 1

def runTimed (c : CounterPropagation.Prices) (player : Bool)
    (b : OriginSolverData.Bundle C p E letter) (s : Ready C p b) : Ready C p b × Nat :=
  let r := CounterPropagation.runTimed c (owner C p b) player b.data.predecessors b.bounded_ok
    (b.game.values.graph.vertexCount - s.state.queue.cursor) s.state
  (⟨r.1, CounterPropagation.runTimed_invariant c (owner C p b) player
      b.game.values.graph.rows b.data.predecessors b.bounded_ok b.multiplicity_ok _ s.state s.correct⟩,
    r.2 + 1)

theorem runTimed_exhausted (c : CounterPropagation.Prices) (player : Bool)
    (b : OriginSolverData.Bundle C p E letter) (s : Ready C p b) :
    (runTimed C p c player b s).1.state.queue.cursor =
      (runTimed C p c player b s).1.state.queue.items.size := by
  have h := WorkQueue.cursor_le s.state.queue
  exact CounterPropagation.runTimed_exhausted c (owner C p b) player _ b.bounded_ok _ s.state (by omega)

theorem runTimed_zero_iff (c : CounterPropagation.Prices) (player : Bool)
    (b : OriginSolverData.Bundle C p E letter) (s : Ready C p b)
    (i : Fin b.game.values.graph.vertexCount) :
    degree (runTimed C p c player b s).1.state.counts i = 0 ↔
      ∀ j ∈ IndexedAdjacency.read b.game.values.graph.rows i,
        j ∈ (WorkQueue.done (runTimed C p c player b s).1.state.queue).map Fin.val :=
  CounterPropagation.invariant_zero_iff _ _ (runTimed C p c player b s).1.correct i

theorem runTimed_cost (c : CounterPropagation.Prices) (player : Bool)
    (b : OriginSolverData.Bundle C p E letter) (s : Ready C p b) :
    (runTimed C p c player b s).2 ≤ WorkQueue.popUnit c.queue + 3 +
      CounterPropagation.vertexUnit c * b.game.values.graph.vertexCount +
      CounterPropagation.arcUnit c * IndexedRowMass.mass b.data.predecessors := by
  have h := CounterPropagation.runTimed_cost c (owner C p b) player
    b.data.predecessors b.bounded_ok (b.game.values.graph.vertexCount - s.state.queue.cursor) s.state
  change _ + 1 ≤ _
  omega

theorem prepared_pred_mass (c : OriginEdgeTargets.Prices) (a : IndexedAdjacency.Prices)
    (m : IndexedProgram.ArrayPrices) (copyCell : Nat) (pred deg : IndexedAdjacency.Prices)
    (E : Listing C) (letter : Fin n → P → Bool) :
    IndexedRowMass.mass (OriginSolverData.prepareTimed C p c a m copyCell pred deg E letter).1.data.predecessors =
      (OriginIndexedEdges.prepareTimed C p c E letter).1.2.length := by
  let b := (CappedOrigin.prepareTimed C p c a m copyCell E letter).1
  exact (PredecessorMass.prepare_mass pred deg b.values.graph.rows
    (OriginSolverData.rows_bounded C p b)).trans
      (OriginSolverData.constructed_mass C p c a m copyCell E letter)

theorem compiled_runTimed_linear (c : OriginEdgeTargets.Prices) (a : IndexedAdjacency.Prices)
    (m : IndexedProgram.ArrayPrices) (copyCell : Nat) (pred deg : IndexedAdjacency.Prices)
    (r : CounterPropagation.Prices) (player : Bool) (f : Input P (CoalitionCode Agt))
    (E : Listing C) (letter : Fin n → P → Bool)
    (s : Ready C (compileInput f) (OriginSolverData.prepareTimed C (compileInput f) c a m copyCell pred deg E letter).1) :
    (runTimed C (compileInput f) r player _ s).2 ≤
      WorkQueue.popUnit r.queue + 3 + 2 * CounterPropagation.vertexUnit r + 4 * CounterPropagation.arcUnit r +
      (92 * CounterPropagation.vertexUnit r + 440 * CounterPropagation.arcUnit r) *
        inputNodeCount f * moveVolume C E := by
  have h := runTimed_cost C (compileInput f) r player _ s
  rw [prepared_pred_mass] at h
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
  rw [hvc] at h
  have hvm := Nat.mul_le_mul_left (CounterPropagation.vertexUnit r) hv'
  have hem := Nat.mul_le_mul_left (CounterPropagation.arcUnit r)
    (OriginAdjacency.compiled_edges_length_le C c f E letter)
  nlinarith

end Path2.OriginPropagation
