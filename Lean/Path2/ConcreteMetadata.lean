import Path2.ConcreteAdjacency
import Path2.OriginMetadata

/-! Native owner/priority arrays. Rank cells are computed from the actual mask
Program rows, once; payload erasure occurs only in rank-table proof fields.
Metadata pattern-matches concrete vertices and queries those rank cells.
List-to-array copying is charged explicitly per cached vertex count. The cap,
Program, prepared model and counted label reader are still supplied inputs. -/
namespace Path2.ConcreteMetadata
open ATLExecutable ACGExecutableTransition ACGFiniteListCost CoalitionProfile
open ConcreteVertices ProgramRank CompilerColouring

theorem evalCell_map {P X Y : Type} (g : X → Y) (cells : Array IndexedRank.Cell)
    (node : Node P X Ref) :
    IndexedRank.evalCell cells (PayloadMap.node g node) = IndexedRank.evalCell cells node := by
  cases node <;> try rfl
  · rename_i b A f
    cases b <;> rfl
  · rename_i b A f h
    cases b <;> rfl

theorem packTimed_map {P X Y : Type} (g : X → Y) (m : IndexedProgram.ArrayPrices)
    (capacity : Nat) (rows : List (Node P X Ref)) :
    IndexedRank.packTimed m capacity (rows.map (PayloadMap.node g)) =
      IndexedRank.packTimed m capacity rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih => simp only [List.map_cons, IndexedRank.packTimed, ih, evalCell_map]

variable {P : Type} {a n : Nat} (C : CGS P (Fin a) (Fin n))
variable (p : Program P (Mask a))

/-- Native rows are executed; only the erased specification indexes the type. -/
def rankTimed (m : IndexedProgram.ArrayPrices) :
    IndexedRank.Table decodeCoal (MaskProgram.erased p) × Nat :=
  let r := IndexedRank.packTimed m p.store.next p.store.rows
  (⟨r.1, (IndexedRank.packTimed_size m p.store.next p.store.rows).trans p.store.size_ok,
    by
      intro i
      have hh := IndexedRank.packTimed_spec decodeCoal m p.store.next
        (p.store.rows.map (PayloadMap.node maskCode)) i
      rw [packTimed_map] at hh
      exact hh⟩, r.2 + 1)

theorem rankTimed_refines (m : IndexedProgram.ArrayPrices) :
    rankTimed p m = IndexedRank.prepareTimed decodeCoal m (MaskProgram.erased p) := by
  unfold rankTimed IndexedRank.prepareTimed
  simp only [MaskProgram.erased, PayloadMap.program, PayloadMap.store, packTimed_map]

theorem rankTimed_cost (m : IndexedProgram.ArrayPrices) :
    (rankTimed p m).2 = 2 + OriginMetadata.rankUnit m * p.store.next := by
  simp only [rankTimed, IndexedRank.packTimed_cost, p.store.size_ok, OriginMetadata.rankUnit]
  ring

def owner : Vertex C p → Bool
  | .atOrigin _ _ .state => true
  | .atOrigin _ _ (.support _) => false
  | .atOrigin _ _ (.atom _ (.silent _)) => false
  | .atOrigin _ _ (.atom _ (.box _ _)) => true
  | .atOrigin _ _ (.atom _ (.diamond _ _)) => false
  | .atOrigin _ _ (.choice _ (.box _ _ _)) => false
  | .atOrigin _ _ (.choice _ (.diamond _ _ _)) => true
  | .top => true
  | .bot => false

theorem owner_erasure (v : Vertex C p) :
    owner C p v = OriginArena.ownerAcc C (MaskProgram.erased p) (erase C p v) := by
  cases v with
  | top => rfl
  | bot => rfl
  | atOrigin q s v =>
      cases v with
      | state => rfl
      | support H => rfl
      | atom H x => cases x <;> rfl
      | choice H x => cases x <;> rfl

def record (t : IndexedRank.Table decodeCoal (MaskProgram.erased p)) (cap : Nat)
    (v : Vertex C p) : OriginMetadata.Datum :=
  let colour := match v with
    | .atOrigin q _ _ =>
        let r := IndexedRank.query t q
        2 * (cap - r.1) + rejectionBit r.2
    | .top => 2 * cap + 2
    | .bot => 2 * cap + 3
  ⟨owner C p v, colour⟩

theorem record_refines (t : IndexedRank.Table decodeCoal (MaskProgram.erased p))
    (cap : Nat) (v : Vertex C p) :
    record C p t cap v = OriginMetadata.record C (MaskProgram.erased p) t cap (erase C p v) := by
  cases v with
  | top => rfl
  | bot => rfl
  | atOrigin q s v =>
      cases v with
      | state => rfl
      | support H => rfl
      | atom H x => cases x <;> rfl
      | choice H x => cases x <;> rfl

theorem record_spec (t : IndexedRank.Table decodeCoal (MaskProgram.erased p))
    (cap : Nat) (v : Vertex C p) :
    record C p t cap v = OriginMetadata.spec C (MaskProgram.erased p) cap (erase C p v) := by
  rw [record_refines, OriginMetadata.record_spec]

structure Bundle (letter : Fin n → P → Bool) (cap : Nat) where
  graph : ConcreteAdjacency.Bundle C p letter
  metadata : Array OriginMetadata.Datum
  size_ok : metadata.size = graph.vertexCount
  lookup_ok : ∀ i : Nat, metadata[i]? = (graph.states.vertices[i]?).map
    (fun v => OriginMetadata.spec C (MaskProgram.erased p) cap (erase C p v))

/-- Proof-only semantic view shares actual rows, directory and metadata array. -/
def erasedBundle {letter : Fin n → P → Bool} {cap : Nat} (b : Bundle C p letter cap) :
    OriginMetadata.Bundle C (MaskProgram.erased p) (ConcreteModel.referenceListing C) letter cap :=
  ⟨ConcreteAdjacency.erasedBundle C p b.graph, b.metadata, b.size_ok, by
    intro i
    simpa only [ConcreteAdjacency.erasedBundle, ConcreteEdgeTargets.erasedBundle,
      List.getElem?_map, Option.map_map, Function.comp_def] using b.lookup_ok i⟩

def assembleTimed (m : IndexedProgram.ArrayPrices) (copyCell : Nat)
    {letter : Fin n → P → Bool} (cap : Nat) (b : ConcreteAdjacency.Bundle C p letter)
    (t : IndexedRank.Table decodeCoal (MaskProgram.erased p)) : Bundle C p letter cap × Nat :=
  let r := mapTimed (m.read + 25) (record C p t cap) b.states.vertices
  (⟨b, r.1.toArray,
    by simpa only [r, mapTimed_value, List.size_toArray, List.length_map] using b.count_ok.symm,
    by
      intro i
      have hf : record C p t cap =
          fun v => OriginMetadata.spec C (MaskProgram.erased p) cap (erase C p v) :=
        funext (record_spec C p t cap)
      simp only [List.getElem?_toArray, r, mapTimed_value, List.getElem?_map, hf]⟩,
    r.2 + copyCell * b.vertexCount + 2)

theorem assembleTimed_cost (m : IndexedProgram.ArrayPrices) (copyCell : Nat)
    {letter : Fin n → P → Bool} (cap : Nat) (b : ConcreteAdjacency.Bundle C p letter)
    (t : IndexedRank.Table decodeCoal (MaskProgram.erased p)) :
    (assembleTimed C p m copyCell cap b t).2 =
      3 + OriginMetadata.mapUnit m copyCell * b.vertexCount := by
  simp only [assembleTimed, mapTimed_cost, ← b.count_ok, OriginMetadata.mapUnit]
  ring

def read {letter : Fin n → P → Bool} {cap : Nat} (b : Bundle C p letter cap)
    (i : Fin b.graph.vertexCount) : OriginMetadata.Datum :=
  b.metadata[i.val]'(by rw [b.size_ok]; exact i.isLt)

theorem read_spec {letter : Fin n → P → Bool} {cap : Nat} (b : Bundle C p letter cap)
    (i : Fin b.graph.vertexCount) (v : Vertex C p)
    (hv : b.graph.states.vertices[i.val]? = some v) :
    read C p b i = OriginMetadata.spec C (MaskProgram.erased p) cap (erase C p v) := by
  have hh := b.lookup_ok i.val
  rw [Array.getElem?_eq_getElem (by rw [b.size_ok]; exact i.isLt), hv] at hh
  exact Option.some.inj hh

theorem read_erased {letter : Fin n → P → Bool} {cap : Nat} (b : Bundle C p letter cap)
    (i : Fin b.graph.vertexCount) (v : OriginArena.Vertex C (MaskProgram.erased p))
    (hv : (b.graph.states.vertices[i.val]?).map (erase C p) = some v) :
    read C p b i = OriginMetadata.spec C (MaskProgram.erased p) cap v := by
  apply OriginMetadata.read_spec C (MaskProgram.erased p) (erasedBundle C p b) i v
  simpa only [erasedBundle, ConcreteAdjacency.erasedBundle,
    ConcreteEdgeTargets.erasedBundle, List.getElem?_map] using hv

def queryTimed {letter : Fin n → P → Bool} {cap : Nat}
    (m : IndexedProgram.ArrayPrices) (b : Bundle C p letter cap) (i : Fin b.graph.vertexCount) :
    OriginMetadata.Datum × Nat := (read C p b i, m.read + 1)

theorem queryTimed_value {letter : Fin n → P → Bool} {cap : Nat}
    (m : IndexedProgram.ArrayPrices) (b : Bundle C p letter cap) (i : Fin b.graph.vertexCount)
    (v : Vertex C p) (hv : b.graph.states.vertices[i.val]? = some v) :
    (queryTimed C p m b i).1 = OriginMetadata.spec C (MaskProgram.erased p) cap (erase C p v) :=
  read_spec C p b i v hv

theorem queryTimed_cost {letter : Fin n → P → Bool} {cap : Nat}
    (m : IndexedProgram.ArrayPrices) (b : Bundle C p letter cap) (i : Fin b.graph.vertexCount) :
    (queryTimed C p m b i).2 = m.read + 1 := rfl

theorem read_owner {letter : Fin n → P → Bool} {cap : Nat} (b : Bundle C p letter cap)
    (i : Fin b.graph.vertexCount) (v : Vertex C p)
    (hv : b.graph.states.vertices[i.val]? = some v) : (read C p b i).owner = owner C p v := by
  rw [read_spec C p b i v hv, owner_erasure]
  rfl

theorem read_priority_bound {letter : Fin n → P → Bool} {cap : Nat} (b : Bundle C p letter cap)
    (i : Fin b.graph.vertexCount) : (read C p b i).colour ≤ 2 * cap + 3 :=
  OriginMetadata.read_priority_bound C (MaskProgram.erased p) (erasedBundle C p b) i

variable {raw : TransitionDirectory.Raw (Fin n) a n}
variable (h : TransitionDirectoryCGS.Represents C raw) (model : ConcreteModel.Table raw)
variable (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
variable (equal : Nat) (d : PositionDirectory.Prices) (tagPrice : Nat)
variable (adj : IndexedAdjacency.Prices) (m : IndexedProgram.ArrayPrices) (copyCell : Nat)
variable (labels : Fin n → P → Bool × Nat) (cap : Nat)

def prepareTimed : Bundle C p (fun s x => (labels s x).1) cap × Nat :=
  let x := ConcreteAdjacency.prepareTimed C p h model c keyPrices equal d tagPrice adj labels
  let t := rankTimed p m
  let r := assembleTimed C p m copyCell cap x.1 t.1
  (r.1, x.2 + t.2 + r.2 + 2)

theorem prepareTimed_graph :
    (prepareTimed C p h model c keyPrices equal d tagPrice adj m copyCell labels cap).1.graph =
      (ConcreteAdjacency.prepareTimed C p h model c keyPrices equal d tagPrice adj labels).1 := rfl

theorem prepareTimed_metadata_size :
    (prepareTimed C p h model c keyPrices equal d tagPrice adj m copyCell labels cap).1.metadata.size =
      (OriginCanonical.vertices C (MaskProgram.erased p) (ConcreteModel.referenceListing C)
        (fun s x => (labels s x).1)).length := by
  rw [(prepareTimed C p h model c keyPrices equal d tagPrice adj m copyCell labels cap).1.size_ok,
    prepareTimed_graph, ConcreteAdjacency.prepareTimed_vertexCount]

theorem prepareTimed_nondecreasing
    (hcap : ∀ q, programRank (MaskProgram.erased p) q ≤ cap)
    (i j : Fin (prepareTimed C p h model c keyPrices equal d tagPrice adj m copyCell labels cap).1.graph.vertexCount)
    (he : j.val ∈ IndexedAdjacency.read
      (prepareTimed C p h model c keyPrices equal d tagPrice adj m copyCell labels cap).1.graph.rows i) :
    (read C p (prepareTimed C p h model c keyPrices equal d tagPrice adj m copyCell labels cap).1 i).colour ≤
      (read C p (prepareTimed C p h model c keyPrices equal d tagPrice adj m copyCell labels cap).1 j).colour := by
  obtain ⟨v, w, hv, hw, hedge⟩ :=
    (ConcreteAdjacency.prepareTimed_correspondence C p h model c keyPrices equal d tagPrice adj labels i j.val).mp he
  rw [read_erased C p _ i v hv, read_erased C p _ j w hw]
  exact priority_nondecreasing _ _ cap hcap _ _
    (OriginArena.edge_ranked C (MaskProgram.erased p) (fun s x => (labels s x).1) hedge)

theorem prepareTimed_cost :
    (prepareTimed C p h model c keyPrices equal d tagPrice adj m copyCell labels cap).2 =
      (ConcreteAdjacency.prepareTimed C p h model c keyPrices equal d tagPrice adj labels).2 +
        7 + OriginMetadata.rankUnit m * p.store.next + OriginMetadata.mapUnit m copyCell *
        (ConcreteAdjacency.prepareTimed C p h model c keyPrices equal d tagPrice adj labels).1.vertexCount := by
  simp only [prepareTimed, assembleTimed_cost, rankTimed_cost]
  ring

theorem compiled_prepareTimed_additional (f : Input P (Mask a)) :
    (prepareTimed C (compileInput f) h model c keyPrices equal d tagPrice adj m copyCell labels cap).2 ≤
      (ConcreteAdjacency.prepareTimed C (compileInput f) h model c keyPrices equal d tagPrice adj labels).2 +
        OriginMetadata.extraConstant m copyCell +
        OriginMetadata.extraCoefficient m copyCell * inputNodeCount f * volume C := by
  have hv := ConcreteAdjacency.prepareTimed_vertexCount_bound C (compileInput f)
    h model c keyPrices equal d tagPrice adj labels
  have hs := compileInput_linear_states f
  have hr : (compileInput f).store.next ≤ 2 * inputNodeCount f := by omega
  have hvq := Nat.mul_le_mul_right (volume C) (Nat.mul_le_mul_left 46 hr)
  have hv' : (ConcreteAdjacency.prepareTimed C (compileInput f)
      h model c keyPrices equal d tagPrice adj labels).1.vertexCount ≤
      92 * inputNodeCount f * volume C + 2 := by nlinarith
  have hvm := Nat.mul_le_mul_left (OriginMetadata.mapUnit m copyCell) hv'
  have hrm := Nat.mul_le_mul_left (OriginMetadata.rankUnit m) hr
  have hrt := Nat.mul_le_mul_left (OriginMetadata.rankUnit m * (2 * inputNodeCount f)) (one_le_volume C)
  simp only [Nat.mul_one] at hrt
  rw [prepareTimed_cost]
  unfold OriginMetadata.extraConstant OriginMetadata.extraCoefficient
  nlinarith

theorem compiled_prepareTimed_bound (f : Input P (Mask a))
    (k : Nat) (hk : ∀ s x, (labels s x).2 ≤ k) :
    (prepareTimed C (compileInput f) h model c keyPrices equal d tagPrice adj m copyCell labels cap).2 ≤
      48 + 2 * (PositionDirectory.scanUnit d + ParentOffsets.scanUnit tagPrice) +
        2 * ConcreteEdges.edgeBudget a d + 2 * adj.initCell + 4 * IndexedAdjacency.edgeUnit adj +
        OriginMetadata.extraConstant m copyCell +
        (2 * (c.reserveCell + c.push + 19) + 10 +
          4 * ConcreteAdjacency.blockBudget c keyPrices equal a k d tagPrice adj +
          OriginMetadata.extraCoefficient m copyCell) * inputNodeCount f * volume C := by
  have ha := ConcreteAdjacency.compiled_prepareTimed_bound C h model c keyPrices equal d tagPrice adj labels f k hk
  have hm := compiled_prepareTimed_additional C h model c keyPrices equal d tagPrice adj m copyCell labels cap f
  nlinarith

end Path2.ConcreteMetadata
