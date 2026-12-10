import Path2.IndexedSolverData
import Path2.ConstructedWeakGame

/-! Prepare the first weak-solver data from the actual constructed outgoing
arrays. The game constructor runs once, and its returned rows are transposed
once while caching their lengths. No supplied inverse graph, deduplicator or
semantic vertex decoder is used. Queue propagation and winning decisions are
not implemented by this preparation layer. -/
namespace Path2.OriginSolverData

open ATLExecutable ACGFiniteEnumeration ACGFiniteMoveVolume IndexedSolverData

variable {P Agt : Type} {n : Nat}
variable (C : CGS P Agt (Fin n)) (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt]

theorem rows_bounded {E : Listing C} {letter : Fin n → P → Bool}
    (b : CappedOrigin.Bundle C p E letter) : Bounded b.values.graph.rows := by
  intro i j hj
  obtain ⟨v, w, hv, hw, he⟩ := (b.edge_ok i j).mp hj
  obtain ⟨hb, _⟩ := List.getElem?_eq_some_iff.mp hw
  rw [b.values.graph.count_ok]
  exact hb

structure Bundle (E : Listing C) (letter : Fin n → P → Bool) where
  game : CappedOrigin.Bundle C p E letter
  data : Data game.values.graph.vertexCount
  multiplicity_ok : ∀ i j : Fin game.values.graph.vertexCount,
    (IndexedAdjacency.read data.predecessors j).count i.val =
      (IndexedAdjacency.read game.values.graph.rows i).count j.val
  degree_ok : ∀ i : Fin game.values.graph.vertexCount,
    degree data.degrees i = (IndexedAdjacency.read game.values.graph.rows i).length
  bounded_ok : Bounded data.predecessors

def prepareTimed (c : OriginEdgeTargets.Prices) (a : IndexedAdjacency.Prices)
    (m : IndexedProgram.ArrayPrices) (copyCell : Nat) (pred deg : IndexedAdjacency.Prices)
    (E : Listing C) (letter : Fin n → P → Bool) : Bundle C p E letter × Nat :=
  let x := CappedOrigin.prepareTimed C p c a m copyCell E letter
  let y := IndexedSolverData.prepareTimed pred deg x.1.values.graph.rows (rows_bounded C p x.1)
  (⟨x.1, y.1, IndexedSolverData.prepareTimed_multiplicity _ _ _ _,
      IndexedSolverData.prepareTimed_degree _ _ _ _, IndexedSolverData.prepareTimed_bounded _ _ _ _⟩,
    x.2 + y.2 + 2)

theorem prepareTimed_game (c : OriginEdgeTargets.Prices) (a : IndexedAdjacency.Prices)
    (m : IndexedProgram.ArrayPrices) (copyCell : Nat) (pred deg : IndexedAdjacency.Prices)
    (E : Listing C) (letter : Fin n → P → Bool) :
    (prepareTimed C p c a m copyCell pred deg E letter).1.game =
      (CappedOrigin.prepareTimed C p c a m copyCell E letter).1 := rfl

theorem predecessor_iff {E : Listing C} {letter : Fin n → P → Bool}
    (b : Bundle C p E letter) (i j : Fin b.game.values.graph.vertexCount) :
    i.val ∈ IndexedAdjacency.read b.data.predecessors j ↔
      (ConstructedWeakGame.game C p b.game).arena.E i j := by
  change i.val ∈ IndexedAdjacency.read b.data.predecessors j ↔
    j.val ∈ IndexedAdjacency.read b.game.values.graph.rows i
  rw [← List.count_pos_iff, b.multiplicity_ok, List.count_pos_iff]

theorem degree_pos {E : Listing C} {letter : Fin n → P → Bool}
    (b : Bundle C p E letter) (i : Fin b.game.values.graph.vertexCount) :
    0 < degree b.data.degrees i := by
  rw [b.degree_ok]
  obtain ⟨j, hj⟩ := b.game.total_ok i
  exact List.length_pos_of_mem hj

theorem constructed_mass (c : OriginEdgeTargets.Prices) (a : IndexedAdjacency.Prices)
    (m : IndexedProgram.ArrayPrices) (copyCell : Nat)
    (E : Listing C) (letter : Fin n → P → Bool) :
    IndexedRowMass.mass (CappedOrigin.prepareTimed C p c a m copyCell E letter).1.values.graph.rows =
      (OriginIndexedEdges.prepareTimed C p c E letter).1.2.length :=
  IndexedRowMass.prepareTimed_mass a _ _ _

theorem prepareTimed_cost (c : OriginEdgeTargets.Prices) (a : IndexedAdjacency.Prices)
    (m : IndexedProgram.ArrayPrices) (copyCell : Nat) (pred deg : IndexedAdjacency.Prices)
    (E : Listing C) (letter : Fin n → P → Bool) :
    (prepareTimed C p c a m copyCell pred deg E letter).2 =
      (CappedOrigin.prepareTimed C p c a m copyCell E letter).2 + 4 +
        vertexUnit pred deg * (OriginCanonical.vertices C p E letter).length +
        arcUnit pred * (OriginIndexedEdges.prepareTimed C p c E letter).1.2.length := by
  have hv : (CappedOrigin.prepareTimed C p c a m copyCell E letter).1.values.graph.vertexCount =
      (OriginCanonical.vertices C p E letter).length :=
    OriginAdjacency.prepareTimed_vertexCount C p c a E letter
  simp only [prepareTimed, IndexedSolverData.prepareTimed_cost, constructed_mass, hv]
  ring

def extraConstant (pred deg : IndexedAdjacency.Prices) : Nat :=
  4 + 2 * vertexUnit pred deg + 4 * arcUnit pred

def extraCoefficient (pred deg : IndexedAdjacency.Prices) : Nat :=
  92 * vertexUnit pred deg + 440 * arcUnit pred

theorem compiled_prepareTimed_additional (c : OriginEdgeTargets.Prices) (a : IndexedAdjacency.Prices)
    (m : IndexedProgram.ArrayPrices) (copyCell : Nat) (pred deg : IndexedAdjacency.Prices)
    (f : Input P (CoalitionCode Agt)) (E : Listing C) (letter : Fin n → P → Bool) :
    (prepareTimed C (compileInput f) c a m copyCell pred deg E letter).2 ≤
      (CappedOrigin.prepareTimed C (compileInput f) c a m copyCell E letter).2 +
        extraConstant pred deg + extraCoefficient pred deg * inputNodeCount f * moveVolume C E := by
  have hv := CanonicalConstruction.verticesTimed_length C (compileInput f)
    c.preparation.vertices E letter
  rw [CanonicalConstruction.verticesTimed_value, ACGFiniteEnumerationSize.programStateList_length] at hv
  have hq := compileInput_linear_states f
  have hvq := Nat.mul_le_mul_right (moveVolume C E) (Nat.mul_le_mul_left 23 hq)
  have hv' : (OriginCanonical.vertices C (compileInput f) E letter).length ≤
      92 * inputNodeCount f * moveVolume C E + 2 := by nlinarith
  have hvm := Nat.mul_le_mul_left (vertexUnit pred deg) hv'
  have he := Nat.mul_le_mul_left (arcUnit pred)
    (OriginAdjacency.compiled_edges_length_le C c f E letter)
  rw [prepareTimed_cost]
  unfold extraConstant extraCoefficient
  nlinarith

theorem compiled_prepareTimed_linear (c : OriginEdgeTargets.Prices) (a : IndexedAdjacency.Prices)
    (m : IndexedProgram.ArrayPrices) (copyCell : Nat) (pred deg : IndexedAdjacency.Prices)
    (f : Input P (CoalitionCode Agt)) (E : Listing C) (letter : Fin n → P → Bool) :
    (prepareTimed C (compileInput f) c a m copyCell pred deg E letter).2 ≤
      50 + 2 * PositionDirectory.scanUnit c.preparation.directory + 2 * ParentOffsets.scanUnit c.tag +
        2 * OriginIndexedEdges.edgeBudget c + 2 * a.initCell + 4 * IndexedAdjacency.edgeUnit a +
        OriginMetadata.extraConstant m copyCell + extraConstant pred deg +
        (2 * (c.preparation.vertices.base.arrays.reserveCell + c.preparation.vertices.base.arrays.push + 19) +
          5 + 4 * OriginAdjacency.blockBudget c a + OriginMetadata.extraCoefficient m copyCell +
          2 * RankCap.scanUnit m + extraCoefficient pred deg) * inputNodeCount f * moveVolume C E := by
  have hc := CappedOrigin.compiled_prepareTimed_linear C c a m copyCell f E letter
  have hx := compiled_prepareTimed_additional C c a m copyCell pred deg f E letter
  nlinarith

theorem prepared_initial_win_iff_models (c : OriginEdgeTargets.Prices) (a : IndexedAdjacency.Prices)
    (m : IndexedProgram.ArrayPrices) (copyCell : Nat) (pred deg : IndexedAdjacency.Prices)
    (f : Input P (CoalitionCode Agt)) (E : Listing C) (letter : Fin n → P → Bool)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a) :
    let b := (prepareTimed C (compileInput f) c a m copyCell pred deg E letter).1
    WinningRegionAcc (ConstructedWeakGame.game C (compileInput f) b.game)
      (ConstructedWeakGame.initial C (compileInput f) b.game) ↔
        models C C.s0 (inputMeaning decodeCoal f) :=
  ConstructedWeakGame.compiled_initial_win_iff_models C f _ hletter

end Path2.OriginSolverData
