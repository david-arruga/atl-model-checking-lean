import ATLWeakGames.PersistentAttractor
import ATLWeakGames.OriginAttractor

/-!
# Relative attractors on the prepared graph

Successive phases reuse the marks and residual counters of the constructed game. Each phase
computes an attractor in the part of the arena that remains active.
-/
namespace ATLWeakGames.OriginPersistentAttractor

open ATLExecutable ACGFiniteEnumeration ACGFiniteMoveVolume

variable {P Agt : Type} {n : Nat}
variable (C : CGS P Agt (Fin n)) (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt]
variable {E : Listing C} {letter : Fin n → P → Bool}

structure Ready (b : OriginSolverData.Bundle C p E letter) where
  state : CounterPropagation.State b.game.values.graph.vertexCount
  correct : PersistentAttractor.Boundary b.game.values.graph.rows state

theorem initial_boundary (q : WorkQueue.Prices) (b : OriginSolverData.Bundle C p E letter) :
    PersistentAttractor.Boundary b.game.values.graph.rows
      (OriginPropagation.initTimed C p q b).1.state := by
  refine ⟨(OriginPropagation.initTimed C p q b).1.correct, rfl, ?_⟩
  intro i _
  obtain ⟨j, he⟩ := b.game.total_ok i
  refine ⟨j, he, ?_⟩
  simp [PersistentAttractor.active, OriginPropagation.initTimed, WorkQueue.emptyTimed]

def phaseTimed (c : CounterPropagation.Prices) (player : Bool)
    (b : OriginSolverData.Bundle C p E letter) (s : Ready C p b)
    (seeds : List (Fin b.game.values.graph.vertexCount)) : Ready C p b × Nat :=
  let r := PersistentAttractor.phaseTimed c (OriginPropagation.owner C p b) player
    b.data.predecessors b.bounded_ok s.state seeds
  (⟨r.1, PersistentAttractor.phaseTimed_boundary c (OriginPropagation.owner C p b) player
    b.game.values.graph.rows b.data.predecessors (OriginSolverData.rows_bounded C p b.game)
    b.bounded_ok b.multiplicity_ok s.state s.correct seeds⟩, r.2 + 1)

theorem phaseTimed_relative_iff (c : CounterPropagation.Prices) (player : Bool)
    (b : OriginSolverData.Bundle C p E letter) (s : Ready C p b)
    (seeds : List (Fin b.game.values.graph.vertexCount)) (i : Fin b.game.values.graph.vertexCount) :
    (PersistentAttractor.active s.state i ∧
      (SeededPropagation.markedTimed c.queue (phaseTimed C p c player b s
        seeds).1.state i).1 = true) ↔
    RelativeAttractor.Region (ConstructedWeakGame.game C p b.game).arena.E
      (OriginPropagation.owner C p b) player (PersistentAttractor.active s.state) seeds i := by
  rw [SeededPropagation.markedTimed_iff]
  exact PersistentAttractor.phaseTimed_relative_iff c (OriginPropagation.owner C p b) player
    b.game.values.graph.rows b.data.predecessors (OriginSolverData.rows_bounded C p b.game)
    b.bounded_ok b.multiplicity_ok s.state s.correct seeds i

theorem phaseTimed_mark_iff (c : CounterPropagation.Prices) (player : Bool)
    (b : OriginSolverData.Bundle C p E letter) (s : Ready C p b)
    (seeds : List (Fin b.game.values.graph.vertexCount)) (i : Fin b.game.values.graph.vertexCount) :
    (SeededPropagation.markedTimed c.queue (phaseTimed C p c player b s seeds).1.state i).1 = true ↔
      i ∈ s.state.queue.items.toList ∨
      RelativeAttractor.Region (ConstructedWeakGame.game C p b.game).arena.E
        (OriginPropagation.owner C p b) player (PersistentAttractor.active s.state) seeds i := by
  constructor
  · intro hi
    by_cases ho : i ∈ s.state.queue.items.toList
    · exact Or.inl ho
    · exact Or.inr ((phaseTimed_relative_iff C p c player b s seeds i).mp ⟨ho, hi⟩)
  · rintro (ho | hr)
    · apply (SeededPropagation.markedTimed_iff _ _ _).mpr
      exact PersistentAttractor.phaseTimed_mono c (OriginPropagation.owner C p b) player
        b.data.predecessors b.bounded_ok s.state seeds i ho
    · exact ((phaseTimed_relative_iff C p c player b s seeds i).mpr hr).2

theorem phaseTimed_potential (c : CounterPropagation.Prices) (player : Bool)
    (b : OriginSolverData.Bundle C p E letter) (s : Ready C p b)
    (seeds : List (Fin b.game.values.graph.vertexCount)) :
    (phaseTimed C p c player b s seeds).2 +
      PropagationAmortized.potential c b.data.predecessors (phaseTimed C p c
        player b s seeds).1.state ≤
      WorkQueue.popUnit c.queue + 6 + (WorkQueue.requestUnit c.queue + 3) * seeds.length +
        PropagationAmortized.potential c b.data.predecessors s.state := by
  have h := PersistentAttractor.phaseTimed_potential c (OriginPropagation.owner C p b) player
    b.data.predecessors b.bounded_ok s.state seeds
  simp only [phaseTimed]
  omega

def runScheduleTimed (c : CounterPropagation.Prices) (b : OriginSolverData.Bundle C p E letter)
    (qs : List (Bool × List (Fin b.game.values.graph.vertexCount))) : Ready C p b × Nat :=
  let s := OriginPropagation.initTimed C p c.queue b
  let r := PersistentAttractor.phasesTimed c (OriginPropagation.owner C p b)
    b.data.predecessors b.bounded_ok qs s.1.state
  (⟨r.1, PersistentAttractor.phasesTimed_boundary c (OriginPropagation.owner C p b)
    b.game.values.graph.rows b.data.predecessors (OriginSolverData.rows_bounded C p b.game)
    b.bounded_ok b.multiplicity_ok qs s.1.state (initial_boundary C p c.queue b)⟩,
    s.2 + r.2 + 1)

theorem runScheduleTimed_boundary (c : CounterPropagation.Prices)
    (b : OriginSolverData.Bundle C p E letter)
    (qs : List (Bool × List (Fin b.game.values.graph.vertexCount))) :
    PersistentAttractor.Boundary b.game.values.graph.rows (runScheduleTimed C p c b qs).1.state :=
  (runScheduleTimed C p c b qs).1.correct

theorem runScheduleTimed_cost (c : CounterPropagation.Prices)
    (b : OriginSolverData.Bundle C p E letter)
    (qs : List (Bool × List (Fin b.game.values.graph.vertexCount))) :
    (runScheduleTimed C p c b qs).2 ≤
      6 + OriginAttractor.vertexUnit c * b.game.values.graph.vertexCount +
        CounterPropagation.arcUnit c * IndexedRowMass.mass b.data.predecessors +
        (WorkQueue.popUnit c.queue + 8) * qs.length +
        (WorkQueue.requestUnit c.queue + 3) * PersistentAttractor.seedCount qs := by
  have h := PersistentAttractor.phasesTimed_cost c (OriginPropagation.owner C p b)
    b.data.predecessors b.bounded_ok qs (OriginPropagation.initTimed C p c.queue b).1.state
  simp only [Nat.add_mul] at h
  simp only [runScheduleTimed, OriginPropagation.initTimed_cost, OriginAttractor.vertexUnit,
    Nat.add_mul]
  omega

theorem compiled_runScheduleTimed_linear (c : OriginEdgeTargets.Prices) (a :
    IndexedAdjacency.Prices)
    (m : IndexedProgram.ArrayPrices) (copyCell : Nat) (pred deg : IndexedAdjacency.Prices)
    (r : CounterPropagation.Prices) (f : Input P (CoalitionCode Agt))
    (E : Listing C) (letter : Fin n → P → Bool)
    (qs : List (Bool × List (Fin (OriginSolverData.prepareTimed C
      (compileInput f) c a m copyCell pred deg E letter).1.game.values.graph.vertexCount))) :
    (runScheduleTimed C (compileInput f) r
      (OriginSolverData.prepareTimed C (compileInput f) c a m copyCell pred deg E letter).1 qs).2 ≤
      6 + 2 * OriginAttractor.vertexUnit r + 4 * CounterPropagation.arcUnit r +
      (92 * OriginAttractor.vertexUnit r + 440 * CounterPropagation.arcUnit
        r) * inputNodeCount f * moveVolume C E +
      (WorkQueue.popUnit r.queue + 8) * qs.length +
      (WorkQueue.requestUnit r.queue + 3) * PersistentAttractor.seedCount qs := by
  have h := runScheduleTimed_cost C (compileInput f) r
    (OriginSolverData.prepareTimed C (compileInput f) c a m copyCell pred deg E letter).1 qs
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
  have hvm := Nat.mul_le_mul_left (OriginAttractor.vertexUnit r) hvb
  have hem := Nat.mul_le_mul_left (CounterPropagation.arcUnit r)
    (OriginAdjacency.compiled_edges_length_le C c f E letter)
  nlinarith

end ATLWeakGames.OriginPersistentAttractor
