import Path2.RankCap

/-! One construction supplies its own sufficient cap, adjacency and metadata.
The rank table is prepared once and reused by the maximum scan and metadata
assembly. All certificates below are proved from these actual computations.
Program compilation, dense input conversion and backend prices stay separate. -/
namespace Path2.CappedOrigin

open ATLExecutable ACGFiniteEnumeration ACGFiniteMoveVolume ProgramRank

variable {P Agt : Type} {n : Nat}
variable (C : CGS P Agt (Fin n)) (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt]

structure Bundle (E : Listing C) (letter : Fin n → P → Bool) where
  cap : Nat
  values : OriginMetadata.Bundle C p E letter cap
  cap_ok : ∀ q, programRank p q ≤ cap
  edge_ok : ∀ (i : Fin values.graph.vertexCount) (j : Nat),
    j ∈ IndexedAdjacency.read values.graph.rows i ↔
      OriginIndexedEdges.AtEdge C p values.graph.states i.val j
  total_ok : ∀ i : Fin values.graph.vertexCount,
    ∃ j : Fin values.graph.vertexCount, j.val ∈ IndexedAdjacency.read values.graph.rows i

def prepareTimed (c : OriginEdgeTargets.Prices) (a : IndexedAdjacency.Prices)
    (m : IndexedProgram.ArrayPrices) (copyCell : Nat) (E : Listing C)
    (letter : Fin n → P → Bool) : Bundle C p E letter × Nat :=
  let x := OriginAdjacency.prepareTimed C p c a E letter
  let t := IndexedRank.prepareTimed decodeCoal m p
  let z := RankCap.capTimed m t.1
  let r := OriginMetadata.assembleTimed C p m copyCell z.1 x.1 t.1
  (⟨z.1, r.1, RankCap.capTimed_covers m t.1,
      OriginAdjacency.prepareTimed_correspondence C p c a E letter,
      by
        intro i
        obtain ⟨j, hj⟩ := OriginAdjacency.prepareTimed_total C p c a E letter i
        exact ⟨⟨j, OriginAdjacency.prepareTimed_targets_bounded C p c a E letter i j hj⟩, hj⟩⟩,
    x.2 + t.2 + z.2 + r.2 + 4)

theorem prepareTimed_values (c : OriginEdgeTargets.Prices) (a : IndexedAdjacency.Prices)
    (m : IndexedProgram.ArrayPrices) (copyCell : Nat) (E : Listing C)
    (letter : Fin n → P → Bool) :
    (prepareTimed C p c a m copyCell E letter).1.values =
      (OriginMetadata.prepareTimed C p c a m copyCell E letter
        (prepareTimed C p c a m copyCell E letter).1.cap).1 := rfl

theorem prepareTimed_cost (c : OriginEdgeTargets.Prices) (a : IndexedAdjacency.Prices)
    (m : IndexedProgram.ArrayPrices) (copyCell : Nat) (E : Listing C)
    (letter : Fin n → P → Bool) :
    (prepareTimed C p c a m copyCell E letter).2 =
      (OriginMetadata.prepareTimed C p c a m copyCell E letter
        (prepareTimed C p c a m copyCell E letter).1.cap).2 +
        3 + RankCap.scanUnit m * p.store.next := by
  simp only [prepareTimed, OriginMetadata.prepareTimed, RankCap.capTimed_cost]
  omega

theorem compiled_cap_bound (c : OriginEdgeTargets.Prices) (a : IndexedAdjacency.Prices)
    (m : IndexedProgram.ArrayPrices) (copyCell : Nat) (f : Input P (CoalitionCode Agt))
    (E : Listing C) (letter : Fin n → P → Bool) :
    (prepareTimed C (compileInput f) c a m copyCell E letter).1.cap ≤ inputNodeCount f + 1 :=
  RankCap.compiled_capTimed_bound m f _

theorem compiled_prepareTimed_linear (c : OriginEdgeTargets.Prices) (a : IndexedAdjacency.Prices)
    (m : IndexedProgram.ArrayPrices) (copyCell : Nat) (f : Input P (CoalitionCode Agt))
    (E : Listing C) (letter : Fin n → P → Bool) :
    (prepareTimed C (compileInput f) c a m copyCell E letter).2 ≤
      50 + 2 * PositionDirectory.scanUnit c.preparation.directory + 2 * ParentOffsets.scanUnit c.tag +
        2 * OriginIndexedEdges.edgeBudget c + 2 * a.initCell + 4 * IndexedAdjacency.edgeUnit a +
        OriginMetadata.extraConstant m copyCell +
        (2 * (c.preparation.vertices.base.arrays.reserveCell + c.preparation.vertices.base.arrays.push + 19) +
          5 + 4 * OriginAdjacency.blockBudget c a + OriginMetadata.extraCoefficient m copyCell +
          2 * RankCap.scanUnit m) * inputNodeCount f * moveVolume C E := by
  have hm := OriginMetadata.compiled_prepareTimed_linear C c a m copyCell f E letter
    (prepareTimed C (compileInput f) c a m copyCell E letter).1.cap
  have hq := compileInput_linear_states f
  have hr : (compileInput f).store.next ≤ 2 * inputNodeCount f := by omega
  have hrm := Nat.mul_le_mul_left (RankCap.scanUnit m) hr
  have hT := OriginOccurrenceIndex.one_le_moveVolume C E
  have hrt := Nat.mul_le_mul_left (RankCap.scanUnit m * (2 * inputNodeCount f)) hT
  simp only [Nat.mul_one] at hrt
  rw [prepareTimed_cost]
  nlinarith

end Path2.CappedOrigin
