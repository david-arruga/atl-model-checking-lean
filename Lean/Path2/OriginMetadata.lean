import Path2.IndexedRank
import Path2.OriginAdjacency
import Path2.OriginWeakGame

/-! Construct owner/priority records for the actual returned canonical vertices.
The rank/acceptance table and adjacency preparation each run once. A timed map
uses direct rank-table reads, then List.toArray packs its output in order.
copyCell is the explicit per-cell price of that list-to-array primitive,
including allocation/copying; its machine implementation is not verified here.
The cached vertex count prices this conversion without a runtime length scan.
Program and cap are inputs: compilation and producing a sufficient cap are
not hidden inside this counter. Rank-cap conditions occur only in weak-order
theorems, not in metadata correspondence or construction-cost statements. -/
namespace Path2.OriginMetadata

open ATLExecutable ACGFiniteEnumeration ACGFiniteMoveVolume ACGFiniteListCost
  ACGFinitePreparationPrimitives OriginArena ProgramRank

variable {P Agt : Type} {n : Nat}
variable (C : CGS P Agt (Fin n)) (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt]

structure Datum where
  owner : Bool
  colour : Nat

def spec (cap : Nat) (v : Vertex C p) : Datum :=
  ⟨ownerAcc C p v, priority (programRank p) (programFlag p) cap (tag C p v)⟩

def record (t : IndexedRank.Table decodeCoal p) (cap : Nat) (v : Vertex C p) : Datum :=
  let colour := match tag C p v with
    | .live q =>
        let r := IndexedRank.query t q
        2 * (cap - r.1) + rejectionBit r.2
    | .win => 2 * cap + 2
    | .lose => 2 * cap + 3
  ⟨ownerAcc C p v, colour⟩

theorem record_spec (t : IndexedRank.Table decodeCoal p) (cap : Nat) (v : Vertex C p) :
    record C p t cap v = spec C p cap v := by
  cases v <;> simp only [record, spec, tag, IndexedRank.query_spec,
    programRank, programFlag, priority]

def mapUnit (m : IndexedProgram.ArrayPrices) (copyCell : Nat) : Nat :=
  m.read + 28 + copyCell

def rankUnit (m : IndexedProgram.ArrayPrices) : Nat := m.reserveCell + IndexedRank.rowUnit m

structure Bundle (E : Listing C) (letter : Fin n → P → Bool) (cap : Nat) where
  graph : OriginAdjacency.Bundle C p E letter
  metadata : Array Datum
  size_ok : metadata.size = graph.vertexCount
  lookup_ok : ∀ i : Nat, metadata[i]? = (graph.states.vertices[i]?).map (spec C p cap)

def assembleTimed (m : IndexedProgram.ArrayPrices) (copyCell : Nat)
    {E : Listing C} {letter : Fin n → P → Bool} (cap : Nat)
    (b : OriginAdjacency.Bundle C p E letter) (t : IndexedRank.Table decodeCoal p) :
    Bundle C p E letter cap × Nat :=
  let r := mapTimed (m.read + 25) (record C p t cap) b.states.vertices
  (⟨b, r.1.toArray,
      by simpa only [r, mapTimed_value, List.size_toArray, List.length_map] using b.count_ok.symm,
      by
        intro i
        have hf : record C p t cap = spec C p cap := funext (record_spec C p t cap)
        simp only [List.getElem?_toArray, r, mapTimed_value, List.getElem?_map, hf]⟩,
    r.2 + copyCell * b.vertexCount + 2)

theorem assembleTimed_cost (m : IndexedProgram.ArrayPrices) (copyCell : Nat)
    {E : Listing C} {letter : Fin n → P → Bool} (cap : Nat)
    (b : OriginAdjacency.Bundle C p E letter) (t : IndexedRank.Table decodeCoal p) :
    (assembleTimed C p m copyCell cap b t).2 = 3 + mapUnit m copyCell * b.vertexCount := by
  simp only [assembleTimed, mapTimed_cost, ← b.count_ok, mapUnit]
  ring

def prepareTimed (c : OriginEdgeTargets.Prices) (a : IndexedAdjacency.Prices)
    (m : IndexedProgram.ArrayPrices) (copyCell : Nat) (E : Listing C)
    (letter : Fin n → P → Bool) (cap : Nat) : Bundle C p E letter cap × Nat :=
  let x := OriginAdjacency.prepareTimed C p c a E letter
  let t := IndexedRank.prepareTimed decodeCoal m p
  let r := assembleTimed C p m copyCell cap x.1 t.1
  (r.1, x.2 + t.2 + r.2 + 2)

theorem prepareTimed_graph (c : OriginEdgeTargets.Prices) (a : IndexedAdjacency.Prices)
    (m : IndexedProgram.ArrayPrices) (copyCell : Nat) (E : Listing C)
    (letter : Fin n → P → Bool) (cap : Nat) :
    (prepareTimed C p c a m copyCell E letter cap).1.graph =
      (OriginAdjacency.prepareTimed C p c a E letter).1 := rfl

theorem prepareTimed_metadata_size (c : OriginEdgeTargets.Prices) (a : IndexedAdjacency.Prices)
    (m : IndexedProgram.ArrayPrices) (copyCell : Nat) (E : Listing C)
    (letter : Fin n → P → Bool) (cap : Nat) :
    (prepareTimed C p c a m copyCell E letter cap).1.metadata.size =
      (OriginCanonical.vertices C p E letter).length := by
  rw [(prepareTimed C p c a m copyCell E letter cap).1.size_ok,
    prepareTimed_graph, OriginAdjacency.prepareTimed_vertexCount]

def read {E : Listing C} {letter : Fin n → P → Bool} {cap : Nat}
    (b : Bundle C p E letter cap) (i : Fin b.graph.vertexCount) : Datum :=
  b.metadata[i.val]'(by rw [b.size_ok]; exact i.isLt)

theorem read_spec {E : Listing C} {letter : Fin n → P → Bool} {cap : Nat}
    (b : Bundle C p E letter cap) (i : Fin b.graph.vertexCount) (v : Vertex C p)
    (hv : b.graph.states.vertices[i.val]? = some v) : read C p b i = spec C p cap v := by
  have h := b.lookup_ok i.val
  rw [Array.getElem?_eq_getElem (by rw [b.size_ok]; exact i.isLt), hv] at h
  exact Option.some.inj h

def queryTimed {E : Listing C} {letter : Fin n → P → Bool} {cap : Nat}
    (m : IndexedProgram.ArrayPrices) (b : Bundle C p E letter cap)
    (i : Fin b.graph.vertexCount) : Datum × Nat := (read C p b i, m.read + 1)

theorem queryTimed_value {E : Listing C} {letter : Fin n → P → Bool} {cap : Nat}
    (m : IndexedProgram.ArrayPrices) (b : Bundle C p E letter cap)
    (i : Fin b.graph.vertexCount) (v : Vertex C p)
    (hv : b.graph.states.vertices[i.val]? = some v) :
    (queryTimed C p m b i).1 = spec C p cap v := read_spec C p b i v hv

theorem queryTimed_cost {E : Listing C} {letter : Fin n → P → Bool} {cap : Nat}
    (m : IndexedProgram.ArrayPrices) (b : Bundle C p E letter cap)
    (i : Fin b.graph.vertexCount) : (queryTimed C p m b i).2 = m.read + 1 := rfl

theorem read_owner {E : Listing C} {letter : Fin n → P → Bool} {cap : Nat}
    (b : Bundle C p E letter cap) (i : Fin b.graph.vertexCount) (v : Vertex C p)
    (hv : b.graph.states.vertices[i.val]? = some v) :
    (read C p b i).owner = ownerAcc C p v := by rw [read_spec C p b i v hv]; rfl

theorem read_weak_priority {E : Listing C} {letter : Fin n → P → Bool} {cap : Nat}
    (b : Bundle C p E letter cap) (i : Fin b.graph.vertexCount)
    (v : OriginGame.OVertex C p letter)
    (hv : b.graph.states.vertices[i.val]? = some v.val) :
    (read C p b i).colour = OriginWeakGame.originPriority C p letter cap v := by
  rw [read_spec C p b i v.val hv]
  rfl

theorem read_priority_bound {E : Listing C} {letter : Fin n → P → Bool} {cap : Nat}
    (b : Bundle C p E letter cap) (i : Fin b.graph.vertexCount) :
    (read C p b i).colour ≤ 2 * cap + 3 := by
  have hi : i.val < b.graph.states.vertices.length := b.graph.count_ok ▸ i.isLt
  rw [read_spec C p b i _ (List.getElem?_eq_getElem hi)]
  exact priority_bound _ _ _ _

theorem prepareTimed_nondecreasing (c : OriginEdgeTargets.Prices) (a : IndexedAdjacency.Prices)
    (m : IndexedProgram.ArrayPrices) (copyCell : Nat) (E : Listing C)
    (letter : Fin n → P → Bool) (cap : Nat) (hcap : ∀ q, programRank p q ≤ cap)
    (i j : Fin (prepareTimed C p c a m copyCell E letter cap).1.graph.vertexCount)
    (he : j.val ∈ IndexedAdjacency.read
      (prepareTimed C p c a m copyCell E letter cap).1.graph.rows i) :
    (read C p (prepareTimed C p c a m copyCell E letter cap).1 i).colour ≤
      (read C p (prepareTimed C p c a m copyCell E letter cap).1 j).colour := by
  obtain ⟨v, w, hv, hw, hedge⟩ :=
    (OriginAdjacency.prepareTimed_correspondence C p c a E letter i j.val).mp he
  rw [read_spec C p _ i v hv, read_spec C p _ j w hw]
  exact priority_nondecreasing _ _ cap hcap _ _ (edge_ranked C p letter hedge)

theorem prepareTimed_cost (c : OriginEdgeTargets.Prices) (a : IndexedAdjacency.Prices)
    (m : IndexedProgram.ArrayPrices) (copyCell : Nat) (E : Listing C)
    (letter : Fin n → P → Bool) (cap : Nat) :
    (prepareTimed C p c a m copyCell E letter cap).2 =
      (OriginAdjacency.prepareTimed C p c a E letter).2 + 7 + rankUnit m * p.store.next +
        mapUnit m copyCell * (OriginCanonical.vertices C p E letter).length := by
  simp only [prepareTimed, assembleTimed_cost, IndexedRank.prepareTimed_cost,
    OriginAdjacency.prepareTimed_vertices, OriginAdjacency.prepareTimed_vertexCount,
    rankUnit, mapUnit]
  ring

def extraConstant (m : IndexedProgram.ArrayPrices) (copyCell : Nat) : Nat :=
  7 + 2 * mapUnit m copyCell

def extraCoefficient (m : IndexedProgram.ArrayPrices) (copyCell : Nat) : Nat :=
  2 * rankUnit m + 92 * mapUnit m copyCell

theorem compiled_prepareTimed_additional (c : OriginEdgeTargets.Prices)
    (a : IndexedAdjacency.Prices) (m : IndexedProgram.ArrayPrices) (copyCell : Nat)
    (f : Input P (CoalitionCode Agt)) (E : Listing C) (letter : Fin n → P → Bool) (cap : Nat) :
    (prepareTimed C (compileInput f) c a m copyCell E letter cap).2 ≤
      (OriginAdjacency.prepareTimed C (compileInput f) c a E letter).2 +
        extraConstant m copyCell +
        extraCoefficient m copyCell * inputNodeCount f * moveVolume C E := by
  have hv := CanonicalConstruction.verticesTimed_length C (compileInput f)
    c.preparation.vertices E letter
  rw [CanonicalConstruction.verticesTimed_value, ACGFiniteEnumerationSize.programStateList_length] at hv
  have hq := compileInput_linear_states f
  have hr : (compileInput f).store.next ≤ 2 * inputNodeCount f := by omega
  have hvq := Nat.mul_le_mul_right (moveVolume C E) (Nat.mul_le_mul_left 23 hq)
  have hv' : (OriginCanonical.vertices C (compileInput f) E letter).length ≤
      92 * inputNodeCount f * moveVolume C E + 2 := by nlinarith
  have hvm := Nat.mul_le_mul_left (mapUnit m copyCell) hv'
  have hrm := Nat.mul_le_mul_left (rankUnit m) hr
  have hT := OriginOccurrenceIndex.one_le_moveVolume C E
  have hrt := Nat.mul_le_mul_left (rankUnit m * (2 * inputNodeCount f)) hT
  simp only [Nat.mul_one] at hrt
  rw [prepareTimed_cost]
  unfold extraConstant extraCoefficient
  nlinarith

theorem compiled_prepareTimed_linear (c : OriginEdgeTargets.Prices)
    (a : IndexedAdjacency.Prices) (m : IndexedProgram.ArrayPrices) (copyCell : Nat)
    (f : Input P (CoalitionCode Agt)) (E : Listing C) (letter : Fin n → P → Bool) (cap : Nat) :
    (prepareTimed C (compileInput f) c a m copyCell E letter cap).2 ≤
      47 + 2 * PositionDirectory.scanUnit c.preparation.directory + 2 * ParentOffsets.scanUnit c.tag +
        2 * OriginIndexedEdges.edgeBudget c + 2 * a.initCell + 4 * IndexedAdjacency.edgeUnit a +
        extraConstant m copyCell +
        (2 * (c.preparation.vertices.base.arrays.reserveCell + c.preparation.vertices.base.arrays.push + 19) +
          5 + 4 * OriginAdjacency.blockBudget c a + extraCoefficient m copyCell) *
          inputNodeCount f * moveVolume C E := by
  have ha := OriginAdjacency.compiled_prepareTimed_linear C c a f E letter
  have hm := compiled_prepareTimed_additional C c a m copyCell f E letter cap
  nlinarith

end Path2.OriginMetadata
