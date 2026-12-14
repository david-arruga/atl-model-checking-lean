import ATLWeakGames.ConcreteCapped
import ATLWeakGames.OriginSolverData
import ATLWeakGames.PredecessorMass

/-!
# Predecessors and degrees for the solver

Transpose the outgoing rows and cache their lengths. Each repeated edge contributes
separately to both the predecessor lists and the corresponding degree.
-/
namespace ATLWeakGames.ConcreteSolverData
open ATLExecutable CoalitionProfile ConcreteVertices IndexedSolverData

variable {P : Type} {a n : Nat} (C : CGS P (Fin a) (Fin n))
variable (p : Program P (Mask a))

theorem rows_bounded {letter : Fin n → P → Bool} (b : ConcreteCapped.Bundle C p letter) :
    Bounded b.values.graph.rows :=
  OriginSolverData.rows_bounded C (MaskProgram.erased p) (ConcreteCapped.erasedBundle C p b)

structure Bundle (letter : Fin n → P → Bool) where
  game : ConcreteCapped.Bundle C p letter
  data : Data game.values.graph.vertexCount
  multiplicity_ok : ∀ i j : Fin game.values.graph.vertexCount,
    (IndexedAdjacency.read data.predecessors j).count i.val =
      (IndexedAdjacency.read game.values.graph.rows i).count j.val
  degree_ok : ∀ i : Fin game.values.graph.vertexCount,
    degree data.degrees i = (IndexedAdjacency.read game.values.graph.rows i).length
  bounded_ok : Bounded data.predecessors

/-- The reference view describes the data used directly by the solver. -/
def erasedBundle {letter : Fin n → P → Bool} (b : Bundle C p letter) :
    OriginSolverData.Bundle C (MaskProgram.erased p) (ConcreteModel.referenceListing C) letter :=
  ⟨ConcreteCapped.erasedBundle C p b.game, b.data, b.multiplicity_ok, b.degree_ok, b.bounded_ok⟩

theorem predecessor_iff {letter : Fin n → P → Bool} (b : Bundle C p letter)
    (i j : Fin b.game.values.graph.vertexCount) :
    i.val ∈ IndexedAdjacency.read b.data.predecessors j ↔
      ConcreteEdges.AtEdge C p b.game.values.graph.states i.val j.val := by
  rw [← List.count_pos_iff, b.multiplicity_ok, List.count_pos_iff]
  exact b.game.edge_ok i j.val

theorem degree_pos {letter : Fin n → P → Bool} (b : Bundle C p letter)
    (i : Fin b.game.values.graph.vertexCount) : 0 < degree b.data.degrees i := by
  rw [b.degree_ok]
  obtain ⟨j, hj⟩ := b.game.total_ok i
  exact List.length_pos_of_mem hj

variable {raw : TransitionDirectory.Raw (Fin n) a n}
variable (h : TransitionDirectoryCGS.Represents C raw) (model : ConcreteModel.Table raw)
variable (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
variable (equal : Nat) (d : PositionDirectory.Prices) (tagPrice : Nat)
variable (adj : IndexedAdjacency.Prices) (m : IndexedProgram.ArrayPrices) (copyCell : Nat)
variable (pred deg : IndexedAdjacency.Prices) (labels : Fin n → P → Bool × Nat)

def prepareTimed : Bundle C p (fun s x => (labels s x).1) × Nat :=
  let x := ConcreteCapped.prepareTimed C p h model c keyPrices equal d tagPrice
    adj m copyCell labels
  let y := IndexedSolverData.prepareTimed pred deg x.1.values.graph.rows (rows_bounded C p x.1)
  (⟨x.1, y.1, IndexedSolverData.prepareTimed_multiplicity _ _ _ _,
    IndexedSolverData.prepareTimed_degree _ _ _ _, IndexedSolverData.prepareTimed_bounded _ _ _ _⟩,
    x.2 + y.2 + 2)

theorem prepareTimed_game :
    (prepareTimed C p h model c keyPrices equal d tagPrice adj m copyCell pred deg labels).1.game =
      (ConcreteCapped.prepareTimed C p h model c keyPrices equal d tagPrice
        adj m copyCell labels).1 := rfl

theorem constructed_mass :
    IndexedRowMass.mass (ConcreteCapped.prepareTimed C p h model c keyPrices
      equal d tagPrice adj m copyCell labels).1.values.graph.rows =
      (ConcreteEdges.prepareTimed C p h model c keyPrices equal d tagPrice labels).1.2.length :=
  IndexedRowMass.prepareTimed_mass adj _ _ _

/-- The predecessor lists have one entry per emitted edge occurrence, including repetitions. -/
theorem prepared_pred_mass :
    IndexedRowMass.mass (prepareTimed C p h model c keyPrices equal d tagPrice
      adj m copyCell pred deg labels).1.data.predecessors =
      (ConcreteEdges.prepareTimed C p h model c keyPrices equal d tagPrice labels).1.2.length := by
  let b := (ConcreteCapped.prepareTimed C p h model c keyPrices equal d tagPrice
    adj m copyCell labels).1
  exact (PredecessorMass.prepare_mass pred deg b.values.graph.rows (rows_bounded C p b)).trans
    (constructed_mass C p h model c keyPrices equal d tagPrice adj m copyCell labels)

theorem prepareTimed_cost :
    (prepareTimed C p h model c keyPrices equal d tagPrice adj m copyCell pred deg labels).2 =
      (ConcreteCapped.prepareTimed C p h model c keyPrices equal d tagPrice
        adj m copyCell labels).2 + 4 +
        vertexUnit pred deg *
          (ConcreteCapped.prepareTimed C p h model c keyPrices equal d tagPrice
            adj m copyCell labels).1.values.graph.vertexCount +
        arcUnit pred * (ConcreteEdges.prepareTimed C p h model c keyPrices
          equal d tagPrice labels).1.2.length := by
  simp only [prepareTimed, IndexedSolverData.prepareTimed_cost, constructed_mass]
  ring

theorem compiled_prepareTimed_additional (f : Input P (Mask a)) :
    (prepareTimed C (compileInput f) h model c keyPrices equal d tagPrice adj
      m copyCell pred deg labels).2 ≤
      (ConcreteCapped.prepareTimed C (compileInput f) h model c keyPrices equal
        d tagPrice adj m copyCell labels).2 +
        OriginSolverData.extraConstant pred deg +
        OriginSolverData.extraCoefficient pred deg * inputNodeCount f * volume C := by
  have hv := Nat.mul_le_mul_left (vertexUnit pred deg)
    (ConcreteCapped.compiled_vertexCount_bound C h model c keyPrices equal d
      tagPrice adj m copyCell labels f)
  have he := Nat.mul_le_mul_left (arcUnit pred)
    (ConcreteEdges.compiled_prepareTimed_length C h model f c keyPrices equal d tagPrice labels)
  rw [prepareTimed_cost]
  unfold OriginSolverData.extraConstant OriginSolverData.extraCoefficient
  nlinarith

theorem compiled_prepareTimed_bound (f : Input P (Mask a))
    (k : Nat) (hk : ∀ s x, (labels s x).2 ≤ k) :
    (prepareTimed C (compileInput f) h model c keyPrices equal d tagPrice adj
      m copyCell pred deg labels).2 ≤
      51 + 2 * (PositionDirectory.scanUnit d + ParentOffsets.scanUnit tagPrice) +
        2 * ConcreteEdges.edgeBudget a d + 2 * adj.initCell + 4 * IndexedAdjacency.edgeUnit adj +
        OriginMetadata.extraConstant m copyCell + OriginSolverData.extraConstant pred deg +
        (2 * (c.reserveCell + c.push + 19) + 10 +
          4 * ConcreteAdjacency.blockBudget c keyPrices equal a k d tagPrice adj +
          OriginMetadata.extraCoefficient m copyCell + 2 * RankCap.scanUnit m +
          OriginSolverData.extraCoefficient pred deg) * inputNodeCount f * volume C := by
  have hc := ConcreteCapped.compiled_prepareTimed_bound C h model c keyPrices
    equal d tagPrice adj m copyCell labels f k hk
  have hx := compiled_prepareTimed_additional C h model c keyPrices equal d
    tagPrice adj m copyCell pred deg labels f
  nlinarith

end ATLWeakGames.ConcreteSolverData
