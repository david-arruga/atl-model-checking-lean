import ATLWeakGames.ConcreteEdges
import ATLWeakGames.OriginAdjacency

/-!
# Outgoing rows of the indexed game

The edge list determines an array of outgoing rows. The construction retains the vertex
numbering and state directory used to interpret their endpoints.
-/
namespace ATLWeakGames.ConcreteAdjacency
open ATLExecutable ACGFiniteListCost CoalitionProfile ConcreteVertices

variable {P : Type} {a n : Nat} (C : CGS P (Fin a) (Fin n))
variable (p : Program P (Mask a))

structure Bundle (letter : Fin n → P → Bool) where
  states : ConcreteDirectories.Bundle C p letter
  vertexCount : Nat
  count_ok : vertexCount = states.vertices.length
  rows : IndexedAdjacency.Rows vertexCount

/-- The specification shares the outgoing rows and state directory with the concrete
representation. -/
def erasedBundle {letter : Fin n → P → Bool} (b : Bundle C p letter) :
    OriginAdjacency.Bundle C (MaskProgram.erased p) (ConcreteModel.referenceListing C) letter :=
  ⟨ConcreteEdgeTargets.erasedBundle C p b.states, b.vertexCount,
    by simpa only [ConcreteEdgeTargets.erasedBundle, List.length_map] using b.count_ok, b.rows⟩

variable {raw : TransitionDirectory.Raw (Fin n) a n}
variable (h : TransitionDirectoryCGS.Represents C raw) (model : ConcreteModel.Table raw)
variable (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
variable (equal : Nat) (d : PositionDirectory.Prices) (tagPrice : Nat)
variable (adj : IndexedAdjacency.Prices) (read : Fin n → P → Bool × Nat)

theorem prepared_edges_fit :
    IndexedAdjacency.Fits
      (OriginEdgeTargets.countTimed
        (ConcreteEdges.prepareTimed C p h model c keyPrices equal d tagPrice read).1.1.vertices).1
      (ConcreteEdges.prepareTimed C p h model c keyPrices equal d tagPrice read).1.2 := by
  intro e he
  rw [OriginEdgeTargets.countTimed_value]
  exact (ConcreteEdges.prepareTimed_endpoints C p h model c keyPrices equal d
    tagPrice read e.1 e.2 he).1

def prepareTimed : Bundle C p (fun s x => (read s x).1) × Nat :=
  let x := ConcreteEdges.prepareTimed C p h model c keyPrices equal d tagPrice read
  let z := OriginEdgeTargets.countTimed x.1.1.vertices
  let r := IndexedAdjacency.prepareTimed adj z.1 x.1.2
    (prepared_edges_fit C p h model c keyPrices equal d tagPrice read)
  (⟨x.1.1, z.1, OriginEdgeTargets.countTimed_value _, r.1⟩, x.2 + z.2 + r.2 + 3)

theorem prepareTimed_vertices :
    (prepareTimed C p h model c keyPrices equal d tagPrice adj read).1.states.vertices =
      (ConcreteEdges.prepareTimed C p h model c keyPrices equal d tagPrice read).1.1.vertices := rfl

theorem prepareTimed_erasure :
    (prepareTimed C p h model c keyPrices equal d tagPrice adj read).1.states.vertices.map
      (erase C p) =
      OriginCanonical.vertices C (MaskProgram.erased p) (ConcreteModel.referenceListing C)
        (fun s x => (read s x).1) :=
  (prepareTimed C p h model c keyPrices equal d tagPrice adj read).1.states.vertices_ok

theorem prepareTimed_vertexCount :
    (prepareTimed C p h model c keyPrices equal d tagPrice adj read).1.vertexCount =
      (OriginCanonical.vertices C (MaskProgram.erased p) (ConcreteModel.referenceListing C)
        (fun s x => (read s x).1)).length := by
  rw [← prepareTimed_erasure C p h model c keyPrices equal d tagPrice adj read, List.length_map]
  exact (prepareTimed C p h model c keyPrices equal d tagPrice adj read).1.count_ok

theorem prepareTimed_vertexCount_bound :
    (prepareTimed C p h model c keyPrices equal d tagPrice adj read).1.vertexCount ≤
      46 * p.store.next * volume C + 2 := by
  rw [(prepareTimed C p h model c keyPrices equal d tagPrice adj read).1.count_ok]
  exact ConcreteVertices.verticesTimed_length C p h model c keyPrices equal read

theorem prepareTimed_rows_size :
    (prepareTimed C p h model c keyPrices equal d tagPrice adj read).1.rows.data.size =
      (prepareTimed C p h model c keyPrices equal d tagPrice adj read).1.states.vertices.length :=
  (prepareTimed C p h model c keyPrices equal d tagPrice adj read).1.rows.size_ok.trans
    (prepareTimed C p h model c keyPrices equal d tagPrice adj read).1.count_ok

theorem prepareTimed_correspondence
    (i : Fin (prepareTimed C p h model c keyPrices equal d tagPrice adj read).1.vertexCount)
      (j : Nat) :
    j ∈ IndexedAdjacency.read (prepareTimed C p h model c keyPrices equal d
      tagPrice adj read).1.rows i ↔
      ConcreteEdges.AtEdge C p (prepareTimed C p h model c keyPrices equal d
        tagPrice adj read).1.states i.val j :=
  (IndexedAdjacency.prepareTimed_mem adj _ _
    (prepared_edges_fit C p h model c keyPrices equal d tagPrice read) i j).trans
    (ConcreteEdges.prepareTimed_correspondence C p h model c keyPrices equal
      d tagPrice read i.val j)

theorem prepareTimed_targets_bounded
    (i : Fin (prepareTimed C p h model c keyPrices equal d tagPrice adj read).1.vertexCount)
      (j : Nat)
    (hj : j ∈ IndexedAdjacency.read (prepareTimed C p h model c keyPrices equal
      d tagPrice adj read).1.rows i) :
    j < (prepareTimed C p h model c keyPrices equal d tagPrice adj read).1.vertexCount := by
  obtain ⟨v, w, _, hw, _⟩ :=
    (prepareTimed_correspondence C p h model c keyPrices equal d tagPrice adj read i j).mp hj
  rw [← List.getElem?_map] at hw
  obtain ⟨hb, _⟩ := List.getElem?_eq_some_iff.mp hw
  rw [(prepareTimed C p h model c keyPrices equal d tagPrice adj read).1.count_ok]
  simpa only [List.length_map] using hb

theorem prepareTimed_total
    (i : Fin (prepareTimed C p h model c keyPrices equal d tagPrice adj read).1.vertexCount) :
    ∃ j, j ∈ IndexedAdjacency.read (prepareTimed C p h model c keyPrices equal
      d tagPrice adj read).1.rows i := by
  let b := (prepareTimed C p h model c keyPrices equal d tagPrice adj read).1
  let vs := b.states.vertices.map (erase C p)
  have hi : i.val < vs.length := by
    simpa only [vs, List.length_map, ← b.count_ok] using i.isLt
  let v := vs[i.val]'hi
  have hv : OriginArena.Valid C (MaskProgram.erased p) (fun s x => (read s x).1) v := by
    apply (OriginCanonical.mem_vertices_iff_valid C (MaskProgram.erased p)
      (ConcreteModel.referenceListing C) _ v).mp
    rw [← b.states.vertices_ok]
    exact List.getElem_mem hi
  obtain ⟨w, hw⟩ := OriginArena.valid_has_successor C (MaskProgram.erased p) _ v hv
  have hm : w ∈ vs := by
    change w ∈ b.states.vertices.map (erase C p)
    rw [b.states.vertices_ok]
    exact (OriginCanonical.mem_vertices_iff_valid C (MaskProgram.erased p)
      (ConcreteModel.referenceListing C) _ w).mpr
        (OriginArena.edge_target_valid C (MaskProgram.erased p) _ hw)
  obtain ⟨j, hj, hjw⟩ := List.mem_iff_getElem.mp hm
  refine ⟨j, (prepareTimed_correspondence C p h model c keyPrices equal d
    tagPrice adj read i j).mpr ?_⟩
  refine ⟨v, w, ?_, ?_, hw⟩
  · simpa only [vs, List.getElem?_map] using (List.getElem?_eq_getElem hi)
  · have hh : vs[j]? = some w := by rw [List.getElem?_eq_getElem hj, hjw]
    simpa only [vs, List.getElem?_map] using hh

theorem prepareTimed_query_correspondence
    (i : Fin (prepareTimed C p h model c keyPrices equal d tagPrice adj read).1.vertexCount)
      (j : Nat) :
    j ∈ (IndexedAdjacency.queryTimed adj
      (prepareTimed C p h model c keyPrices equal d tagPrice adj read).1.rows i).1 ↔
      ConcreteEdges.AtEdge C p (prepareTimed C p h model c keyPrices equal d
        tagPrice adj read).1.states i.val j :=
  prepareTimed_correspondence C p h model c keyPrices equal d tagPrice adj read i j

def blockBudget (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
    (equal a k : Nat) (d : PositionDirectory.Prices) (tagPrice : Nat)
    (adj : IndexedAdjacency.Prices) : Nat :=
  ConcreteEdges.blockBudget c keyPrices equal a k d tagPrice +
    23 * (adj.initCell + 3) + 110 * IndexedAdjacency.edgeUnit adj

theorem prepareTimed_bound (k : Nat) (hk : ∀ s x, (read s x).2 ≤ k) :
    (prepareTimed C p h model c keyPrices equal d tagPrice adj read).2 ≤
      48 + 2 * (PositionDirectory.scanUnit d + ParentOffsets.scanUnit tagPrice) +
        2 * ConcreteEdges.edgeBudget a d + 2 * adj.initCell + 4 * IndexedAdjacency.edgeUnit adj +
        (c.reserveCell + c.push + 19) * p.store.next +
        (10 + blockBudget c keyPrices equal a k d tagPrice
          adj * (2 * p.store.next)) * volume C := by
  have hp := ConcreteEdges.prepareTimed_bound C p h model c keyPrices equal d tagPrice read k hk
  have hl : (ConcreteEdges.prepareTimed C p h model c keyPrices equal d tagPrice
    read).1.1.vertices.length ≤
      46 * p.store.next * volume C + 2 :=
    ConcreteVertices.verticesTimed_length C p h model c keyPrices equal read
  have hv := Nat.mul_le_mul_left (adj.initCell + 3) hl
  have he := Nat.mul_le_mul_left (IndexedAdjacency.edgeUnit adj)
    (ConcreteEdges.prepareTimed_length C p h model c keyPrices equal d tagPrice read)
  simp only [prepareTimed, OriginEdgeTargets.countTimed_cost, IndexedAdjacency.prepareTimed_cost,
    OriginEdgeTargets.countTimed_value, blockBudget]
  nlinarith

theorem compiled_prepareTimed_bound (f : Input P (Mask a))
    (k : Nat) (hk : ∀ s x, (read s x).2 ≤ k) :
    (prepareTimed C (compileInput f) h model c keyPrices equal d tagPrice adj read).2 ≤
      48 + 2 * (PositionDirectory.scanUnit d + ParentOffsets.scanUnit tagPrice) +
        2 * ConcreteEdges.edgeBudget a d + 2 * adj.initCell + 4 * IndexedAdjacency.edgeUnit adj +
        (2 * (c.reserveCell + c.push + 19) + 10 +
          4 * blockBudget c keyPrices equal a k d tagPrice adj) * inputNodeCount f * volume C := by
  have hc := prepareTimed_bound C (compileInput f) h model c keyPrices equal
    d tagPrice adj read k hk
  have hs := compileInput_linear_states f
  have hr : (compileInput f).store.next ≤ 2 * inputNodeCount f := by omega
  have hmr := Nat.mul_le_mul_left (c.reserveCell + c.push + 19) hr
  have hmq := Nat.mul_le_mul_right (volume C)
    (Nat.add_le_add_left (Nat.mul_le_mul_left (blockBudget c keyPrices equal
      a k d tagPrice adj) hs) 10)
  have hpp := Nat.mul_le_mul_left ((c.reserveCell + c.push + 19) * (2 * inputNodeCount f))
    (one_le_volume C)
  have ht := Nat.mul_le_mul_right (volume C) (Nat.mul_le_mul_left 10 (inputNodeCount_pos f))
  simp only [Nat.mul_one] at hpp ht
  nlinarith

end ATLWeakGames.ConcreteAdjacency
