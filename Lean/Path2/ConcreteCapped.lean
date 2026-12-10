import Path2.ConcreteMetadata
import Path2.CappedOrigin

/-! Compute a sufficient cap from the native rank table, then reuse that table
for concrete metadata assembly. No cap, graph or rank table is supplied.
The semantic bundle view is proof-only. Program compilation, model preparation
and label preparation are still outside this constructor's source counter. -/
namespace Path2.ConcreteCapped
open ATLExecutable CoalitionProfile ConcreteVertices ProgramRank

variable {P : Type} {a n : Nat} (C : CGS P (Fin a) (Fin n))
variable (p : Program P (Mask a))

structure Bundle (letter : Fin n → P → Bool) where
  cap : Nat
  values : ConcreteMetadata.Bundle C p letter cap
  cap_ok : ∀ q, programRank (MaskProgram.erased p) q ≤ cap
  edge_ok : ∀ (i : Fin values.graph.vertexCount) (j : Nat),
    j ∈ IndexedAdjacency.read values.graph.rows i ↔
      ConcreteEdges.AtEdge C p values.graph.states i.val j
  total_ok : ∀ i : Fin values.graph.vertexCount,
    ∃ j : Fin values.graph.vertexCount, j.val ∈ IndexedAdjacency.read values.graph.rows i

/-- Proof-only view; actual metadata, rows and directory are shared. -/
def erasedBundle {letter : Fin n → P → Bool} (b : Bundle C p letter) :
    CappedOrigin.Bundle C (MaskProgram.erased p) (ConcreteModel.referenceListing C) letter :=
  ⟨b.cap, ConcreteMetadata.erasedBundle C p b.values, b.cap_ok, by
    intro i j
    simpa only [ConcreteMetadata.erasedBundle, ConcreteAdjacency.erasedBundle,
      ConcreteEdgeTargets.erasedBundle, OriginIndexedEdges.AtEdge, ConcreteEdges.AtEdge,
      List.getElem?_map] using b.edge_ok i j, b.total_ok⟩

theorem compiled_rank_bound (f : Input P (Mask a))
    (q : ProgramState (MaskProgram.erased (compileInput f))) :
    programRank (MaskProgram.erased (compileInput f)) q ≤ inputNodeCount f + 1 := by
  have hr : ∀ q : ProgramState (MaskProgram.erased (compileInput f)),
      programRank (MaskProgram.erased (compileInput f)) q ≤ inputNodeCount (MaskInput.mapped f) + 1 := by
    rw [MaskProgram.compiled_erasure]
    exact compiled_program_rank_bound (MaskInput.mapped f)
  simpa only [MaskInput.mapped_size] using hr q

variable {raw : TransitionDirectory.Raw (Fin n) a n}
variable (h : TransitionDirectoryCGS.Represents C raw) (model : ConcreteModel.Table raw)
variable (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
variable (equal : Nat) (d : PositionDirectory.Prices) (tagPrice : Nat)
variable (adj : IndexedAdjacency.Prices) (m : IndexedProgram.ArrayPrices) (copyCell : Nat)
variable (labels : Fin n → P → Bool × Nat)

def prepareTimed : Bundle C p (fun s x => (labels s x).1) × Nat :=
  let x := ConcreteAdjacency.prepareTimed C p h model c keyPrices equal d tagPrice adj labels
  let t := ConcreteMetadata.rankTimed p m
  let z := RankCap.capTimed m t.1
  let r := ConcreteMetadata.assembleTimed C p m copyCell z.1 x.1 t.1
  (⟨z.1, r.1, RankCap.capTimed_covers m t.1,
    ConcreteAdjacency.prepareTimed_correspondence C p h model c keyPrices equal d tagPrice adj labels,
    by
      intro i
      obtain ⟨j, hj⟩ := ConcreteAdjacency.prepareTimed_total C p h model c keyPrices equal d tagPrice adj labels i
      exact ⟨⟨j, ConcreteAdjacency.prepareTimed_targets_bounded
        C p h model c keyPrices equal d tagPrice adj labels i j hj⟩, hj⟩⟩,
    x.2 + t.2 + z.2 + r.2 + 4)

theorem prepareTimed_values :
    (prepareTimed C p h model c keyPrices equal d tagPrice adj m copyCell labels).1.values =
      (ConcreteMetadata.prepareTimed C p h model c keyPrices equal d tagPrice adj m copyCell labels
        (prepareTimed C p h model c keyPrices equal d tagPrice adj m copyCell labels).1.cap).1 := rfl

theorem prepareTimed_graph :
    (prepareTimed C p h model c keyPrices equal d tagPrice adj m copyCell labels).1.values.graph =
      (ConcreteAdjacency.prepareTimed C p h model c keyPrices equal d tagPrice adj labels).1 := rfl

theorem prepareTimed_cap :
    (prepareTimed C p h model c keyPrices equal d tagPrice adj m copyCell labels).1.cap =
      (RankCap.capTimed m (ConcreteMetadata.rankTimed p m).1).1 := rfl

theorem prepareTimed_cost :
    (prepareTimed C p h model c keyPrices equal d tagPrice adj m copyCell labels).2 =
      (ConcreteMetadata.prepareTimed C p h model c keyPrices equal d tagPrice adj m copyCell labels
        (prepareTimed C p h model c keyPrices equal d tagPrice adj m copyCell labels).1.cap).2 +
        3 + RankCap.scanUnit m * p.store.next := by
  have hn : (MaskProgram.erased p).store.next = p.store.next := rfl
  simp only [prepareTimed, ConcreteMetadata.prepareTimed, RankCap.capTimed_cost, hn]
  omega

theorem compiled_cap_bound (f : Input P (Mask a)) :
    (prepareTimed C (compileInput f) h model c keyPrices equal d tagPrice adj m copyCell labels).1.cap ≤
      inputNodeCount f + 1 :=
  RankCap.capTimed_le m (ConcreteMetadata.rankTimed (compileInput f) m).1 _ (compiled_rank_bound f)

theorem compiled_vertexCount_bound (f : Input P (Mask a)) :
    (prepareTimed C (compileInput f) h model c keyPrices equal d tagPrice adj m copyCell labels).1.values.graph.vertexCount ≤
      92 * inputNodeCount f * volume C + 2 := by
  have hv := ConcreteAdjacency.prepareTimed_vertexCount_bound C (compileInput f)
    h model c keyPrices equal d tagPrice adj labels
  have hs := compileInput_linear_states f
  have hr : (compileInput f).store.next ≤ 2 * inputNodeCount f := by omega
  have hm := Nat.mul_le_mul_right (volume C) (Nat.mul_le_mul_left 46 hr)
  rw [prepareTimed_graph]
  nlinarith

theorem compiled_prepareTimed_bound (f : Input P (Mask a))
    (k : Nat) (hk : ∀ s x, (labels s x).2 ≤ k) :
    (prepareTimed C (compileInput f) h model c keyPrices equal d tagPrice adj m copyCell labels).2 ≤
      51 + 2 * (PositionDirectory.scanUnit d + ParentOffsets.scanUnit tagPrice) +
        2 * ConcreteEdges.edgeBudget a d + 2 * adj.initCell + 4 * IndexedAdjacency.edgeUnit adj +
        OriginMetadata.extraConstant m copyCell +
        (2 * (c.reserveCell + c.push + 19) + 10 +
          4 * ConcreteAdjacency.blockBudget c keyPrices equal a k d tagPrice adj +
          OriginMetadata.extraCoefficient m copyCell + 2 * RankCap.scanUnit m) * inputNodeCount f * volume C := by
  have hm := ConcreteMetadata.compiled_prepareTimed_bound C h model c keyPrices equal d tagPrice adj m copyCell labels
    (prepareTimed C (compileInput f) h model c keyPrices equal d tagPrice adj m copyCell labels).1.cap f k hk
  have hs := compileInput_linear_states f
  have hr : (compileInput f).store.next ≤ 2 * inputNodeCount f := by omega
  have hrm := Nat.mul_le_mul_left (RankCap.scanUnit m) hr
  have hrt := Nat.mul_le_mul_left (RankCap.scanUnit m * (2 * inputNodeCount f)) (one_le_volume C)
  simp only [Nat.mul_one] at hrt
  rw [prepareTimed_cost]
  nlinarith

end Path2.ConcreteCapped
