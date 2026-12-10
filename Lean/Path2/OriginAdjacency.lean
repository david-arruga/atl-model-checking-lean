import Path2.IndexedAdjacency
import Path2.OriginIndexedEdges

/-! Constructed origin adjacency, consuming the actual indexed edge-list
preparation exactly once. A counted vertex-length pass provides the array size.
The returned bundle retains that size, the state directory and outgoing rows.
Semantic vertex lookups in the specification are erased; row access is an
array read. Owner/priority metadata, weak solving and backend costs are separate.
-/
namespace Path2.OriginAdjacency

open ATLExecutable ACGFiniteEnumeration ACGFiniteMoveVolume ACGFiniteListCost
  ACGFinitePreparationPrimitives OriginArena ParentOffsets OriginEdgeTargets

variable {P Agt : Type} {n : Nat}
variable (C : CGS P Agt (Fin n)) (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt]

theorem record_length_le (c : OriginEdgeTargets.Prices) {E : Listing C}
    {letter : Fin n → P → Bool} (b : OriginStateDirectory.Bundle C p E letter)
    (t : Terminals C p b) (e : Entry (Vertex C p)) :
    (OriginIndexedEdges.recordTimed C p c b t e).1.length ≤
      2 * (OriginEnumeration.successorList C p E letter e.value).length := by
  have hl := remaining_length_le C p E letter e.value
  have hp := successor_length_pos C p E letter e.value
  cases h : e.parentRef <;>
    simp only [OriginIndexedEdges.recordTimed, h, mapTimed_value, List.length_map,
      List.length_cons, remainingTimed_length] <;> omega

theorem build_edges_length_le (c : OriginEdgeTargets.Prices) {E : Listing C}
    {letter : Fin n → P → Bool} (b : OriginStateDirectory.Bundle C p E letter)
    (es : List (Entry (Vertex C p))) (herase : es.map Entry.value = b.vertices) :
    (OriginIndexedEdges.buildTimed C p c b es).1.length ≤
      2 * OriginSize.rowMass C p E letter b.vertices := by
  have h := PreparedOrigin.flatMap_weighted_length
    (OriginIndexedEdges.recordTimed C p c b (terminalsTimed C p b).1) es
    (fun e => (OriginEnumeration.successorList C p E letter e.value).length) 2
    (fun e _ => record_length_le C p c b _ e)
  have hw : (es.map (fun e => (OriginEnumeration.successorList C p E letter e.value).length)).sum =
      OriginSize.rowMass C p E letter b.vertices := by
    rw [← herase]
    simp only [OriginSize.rowMass, OriginSize.listWeight, List.map_map, Function.comp_def]
  rw [hw] at h
  exact h

theorem edges_length_le (c : OriginEdgeTargets.Prices) (E : Listing C)
    (letter : Fin n → P → Bool) :
    (OriginIndexedEdges.prepareTimed C p c E letter).1.2.length ≤
      110 * (programStateList p).length * moveVolume C E + 4 := by
  have h := build_edges_length_le C p c _ _
    (OriginParentOffsets.prepareTimed_erase C p c.preparation c.tag E letter)
  rw [OriginParentOffsets.prepareTimed_vertices] at h
  have hm := OriginEdgeMass.vertices_mass C p E letter
  change (OriginIndexedEdges.buildTimed C p c
    (OriginParentOffsets.prepareTimed C p c.preparation c.tag E letter).1.1
    (OriginParentOffsets.prepareTimed C p c.preparation c.tag E letter).1.2).1.length ≤ _
  nlinarith

theorem compiled_edges_length_le (c : OriginEdgeTargets.Prices)
    (f : Input P (CoalitionCode Agt)) (E : Listing C) (letter : Fin n → P → Bool) :
    (OriginIndexedEdges.prepareTimed C (compileInput f) c E letter).1.2.length ≤
      440 * inputNodeCount f * moveVolume C E + 4 := by
  have h := edges_length_le C (compileInput f) c E letter
  rw [ACGFiniteEnumerationSize.programStateList_length] at h
  have hm := Nat.mul_le_mul_right (moveVolume C E)
    (Nat.mul_le_mul_left 110 (compileInput_linear_states f))
  nlinarith

structure Bundle (E : Listing C) (letter : Fin n → P → Bool) where
  states : OriginStateDirectory.Bundle C p E letter
  vertexCount : Nat
  count_ok : vertexCount = states.vertices.length
  rows : IndexedAdjacency.Rows vertexCount

theorem prepared_edges_fit (c : OriginEdgeTargets.Prices) (E : Listing C)
    (letter : Fin n → P → Bool) :
    IndexedAdjacency.Fits
      (countTimed (OriginIndexedEdges.prepareTimed C p c E letter).1.1.vertices).1
      (OriginIndexedEdges.prepareTimed C p c E letter).1.2 := by
  intro e he
  rw [countTimed_value]
  exact (OriginIndexedEdges.prepareTimed_endpoints C p c E letter e.1 e.2 he).1

def prepareTimed (c : OriginEdgeTargets.Prices) (a : IndexedAdjacency.Prices)
    (E : Listing C) (letter : Fin n → P → Bool) : Bundle C p E letter × Nat :=
  let x := OriginIndexedEdges.prepareTimed C p c E letter
  let z := countTimed x.1.1.vertices
  let r := IndexedAdjacency.prepareTimed a z.1 x.1.2 (prepared_edges_fit C p c E letter)
  (⟨x.1.1, z.1, countTimed_value _, r.1⟩, x.2 + z.2 + r.2 + 3)

theorem prepareTimed_vertices (c : OriginEdgeTargets.Prices) (a : IndexedAdjacency.Prices)
    (E : Listing C) (letter : Fin n → P → Bool) :
    (prepareTimed C p c a E letter).1.states.vertices = OriginCanonical.vertices C p E letter :=
  OriginIndexedEdges.prepareTimed_vertices C p c E letter

theorem prepareTimed_vertexCount (c : OriginEdgeTargets.Prices) (a : IndexedAdjacency.Prices)
    (E : Listing C) (letter : Fin n → P → Bool) :
    (prepareTimed C p c a E letter).1.vertexCount = (OriginCanonical.vertices C p E letter).length := by
  rw [(prepareTimed C p c a E letter).1.count_ok, prepareTimed_vertices]

theorem prepareTimed_rows_size (c : OriginEdgeTargets.Prices) (a : IndexedAdjacency.Prices)
    (E : Listing C) (letter : Fin n → P → Bool) :
    (prepareTimed C p c a E letter).1.rows.data.size = (OriginCanonical.vertices C p E letter).length :=
  (prepareTimed C p c a E letter).1.rows.size_ok.trans (prepareTimed_vertexCount C p c a E letter)

theorem prepareTimed_correspondence (c : OriginEdgeTargets.Prices) (a : IndexedAdjacency.Prices)
    (E : Listing C) (letter : Fin n → P → Bool)
    (i : Fin (prepareTimed C p c a E letter).1.vertexCount) (j : Nat) :
    j ∈ IndexedAdjacency.read (prepareTimed C p c a E letter).1.rows i ↔
      OriginIndexedEdges.AtEdge C p (prepareTimed C p c a E letter).1.states i.val j := by
  exact (IndexedAdjacency.prepareTimed_mem a _ _ (prepared_edges_fit C p c E letter) i j).trans
    (OriginIndexedEdges.prepareTimed_correspondence C p c E letter i.val j)

theorem prepareTimed_targets_bounded (c : OriginEdgeTargets.Prices) (a : IndexedAdjacency.Prices)
    (E : Listing C) (letter : Fin n → P → Bool)
    (i : Fin (prepareTimed C p c a E letter).1.vertexCount) (j : Nat)
    (hj : j ∈ IndexedAdjacency.read (prepareTimed C p c a E letter).1.rows i) :
    j < (prepareTimed C p c a E letter).1.vertexCount := by
  obtain ⟨v, w, _, hw, _⟩ := (prepareTimed_correspondence C p c a E letter i j).mp hj
  obtain ⟨hb, _⟩ := List.getElem?_eq_some_iff.mp hw
  rw [(prepareTimed C p c a E letter).1.count_ok]
  exact hb

theorem prepareTimed_total (c : OriginEdgeTargets.Prices) (a : IndexedAdjacency.Prices)
    (E : Listing C) (letter : Fin n → P → Bool)
    (i : Fin (prepareTimed C p c a E letter).1.vertexCount) :
    ∃ j, j ∈ IndexedAdjacency.read (prepareTimed C p c a E letter).1.rows i := by
  let b := (prepareTimed C p c a E letter).1
  have hi : i.val < b.states.vertices.length := b.count_ok ▸ i.isLt
  let v := b.states.vertices[i.val]'hi
  have hv : Valid C p letter v := by
    apply (OriginCanonical.mem_vertices_iff_valid C p E letter v).mp
    rw [← b.states.vertices_ok]
    exact List.getElem_mem hi
  obtain ⟨w, hw⟩ := valid_has_successor C p letter v hv
  have hm : w ∈ b.states.vertices := by
    rw [b.states.vertices_ok]
    exact (OriginCanonical.mem_vertices_iff_valid C p E letter w).mpr
      (edge_target_valid C p letter hw)
  obtain ⟨j, hj, hjw⟩ := List.mem_iff_getElem.mp hm
  refine ⟨j, (prepareTimed_correspondence C p c a E letter i j).mpr ?_⟩
  refine ⟨v, w, ?_, ?_, hw⟩
  · exact List.getElem?_eq_getElem hi
  · rw [List.getElem?_eq_getElem hj, hjw]

theorem prepareTimed_query_correspondence (c : OriginEdgeTargets.Prices)
    (a : IndexedAdjacency.Prices) (E : Listing C) (letter : Fin n → P → Bool)
    (i : Fin (prepareTimed C p c a E letter).1.vertexCount) (j : Nat) :
    j ∈ (IndexedAdjacency.queryTimed a (prepareTimed C p c a E letter).1.rows i).1 ↔
      OriginIndexedEdges.AtEdge C p (prepareTimed C p c a E letter).1.states i.val j :=
  prepareTimed_correspondence C p c a E letter i j

def blockBudget (c : OriginEdgeTargets.Prices) (a : IndexedAdjacency.Prices) : Nat :=
  OriginIndexedEdges.blockBudget c + 23 * (a.initCell + 3) + 110 * IndexedAdjacency.edgeUnit a

theorem prepareTimed_bound (c : OriginEdgeTargets.Prices) (a : IndexedAdjacency.Prices)
    (E : Listing C) (letter : Fin n → P → Bool) :
    (prepareTimed C p c a E letter).2 ≤
      47 + 2 * PositionDirectory.scanUnit c.preparation.directory + 2 * scanUnit c.tag +
        2 * OriginIndexedEdges.edgeBudget c + 2 * a.initCell + 4 * IndexedAdjacency.edgeUnit a +
        (c.preparation.vertices.base.arrays.reserveCell + c.preparation.vertices.base.arrays.push + 19) *
          p.store.next +
        (5 + blockBudget c a * (programStateList p).length) * moveVolume C E := by
  have hp := OriginIndexedEdges.prepareTimed_bound C p c E letter
  have hl := CanonicalConstruction.verticesTimed_length C p c.preparation.vertices E letter
  rw [CanonicalConstruction.verticesTimed_value] at hl
  have hv := Nat.mul_le_mul_left (a.initCell + 3) hl
  have he := Nat.mul_le_mul_left (IndexedAdjacency.edgeUnit a) (edges_length_le C p c E letter)
  simp only [prepareTimed, countTimed_cost, IndexedAdjacency.prepareTimed_cost, countTimed_value,
    OriginIndexedEdges.prepareTimed_vertices, blockBudget]
  nlinarith

theorem compiled_prepareTimed_linear (c : OriginEdgeTargets.Prices) (a : IndexedAdjacency.Prices)
    (f : Input P (CoalitionCode Agt)) (E : Listing C) (letter : Fin n → P → Bool) :
    (prepareTimed C (compileInput f) c a E letter).2 ≤
      47 + 2 * PositionDirectory.scanUnit c.preparation.directory + 2 * scanUnit c.tag +
        2 * OriginIndexedEdges.edgeBudget c + 2 * a.initCell + 4 * IndexedAdjacency.edgeUnit a +
        (2 * (c.preparation.vertices.base.arrays.reserveCell + c.preparation.vertices.base.arrays.push + 19) +
          5 + 4 * blockBudget c a) * inputNodeCount f * moveVolume C E := by
  have h := prepareTimed_bound C (compileInput f) c a E letter
  rw [ACGFiniteEnumerationSize.programStateList_length] at h
  have hq := compileInput_linear_states f
  have hr : (compileInput f).store.next ≤ 2 * inputNodeCount f := by omega
  have hmr := Nat.mul_le_mul_left
    (c.preparation.vertices.base.arrays.reserveCell + c.preparation.vertices.base.arrays.push + 19) hr
  have hmq := Nat.mul_le_mul_right (moveVolume C E)
    (Nat.add_le_add_left (Nat.mul_le_mul_left (blockBudget c a) hq) 5)
  have hN := inputNodeCount_pos f
  have hT := OriginOccurrenceIndex.one_le_moveVolume C E
  have hp := Nat.mul_le_mul_left
    ((c.preparation.vertices.base.arrays.reserveCell + c.preparation.vertices.base.arrays.push + 19) *
      (2 * inputNodeCount f)) hT
  have ht := Nat.mul_le_mul_right (moveVolume C E) (Nat.mul_le_mul_left 5 hN)
  simp only [Nat.mul_one] at hp ht
  nlinarith

end Path2.OriginAdjacency
