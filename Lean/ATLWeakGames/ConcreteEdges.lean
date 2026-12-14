import ATLWeakGames.ConcreteEdgeTargets
import ATLWeakGames.OriginIndexedEdges

/-!
# Emitting indexed edges

Parent records supply the structural links. The remaining links use the prepared model and
state directory. The correspondence proof relates these edges to the reference construction.
-/
namespace ATLWeakGames.ConcreteEdges
open ATLExecutable ACGExecutableTransition ACGFiniteEnumeration ACGFiniteMoveVolume
open ACGFiniteListCost ACGFinitePreparationPrimitives CoalitionProfile
open ConcreteVertices ConcreteDirectories ConcreteEdgeTargets ParentOffsets

variable {P : Type} {a n : Nat} (C : CGS P (Fin a) (Fin n))
variable (p : Program P (Mask a))

def parentPairs (e : Entry (Vertex C p)) : List (Nat × Nat) :=
  match e.parentRef with
  | none => []
  | some (i, _) => [(i, e.address)]

def Good {letter : Fin n → P → Bool} (b : Bundle C p letter)
    (es : List (Entry (Vertex C p))) : Prop :=
  OriginIndexedEdges.Good C (MaskProgram.erased p) (erasedBundle C p b)
    (es.map (mapEntry (erase C p)))

def AtEdge {letter : Fin n → P → Bool} (b : Bundle C p letter) (i j : Nat) : Prop :=
  ∃ v w, b.vertices[i]?.map (erase C p) = some v ∧
    b.vertices[j]?.map (erase C p) = some w ∧
    OriginArena.Edge C (MaskProgram.erased p) letter v w

theorem bundle_mass {letter : Fin n → P → Bool} (b : Bundle C p letter) :
    OriginSize.rowMass C (MaskProgram.erased p) (ConcreteModel.referenceListing C) letter
      (erasedBundle C p b).vertices ≤ 110 * p.store.next * volume C + 2 := by
  have hm := OriginEdgeMass.vertices_mass C (MaskProgram.erased p)
    (ConcreteModel.referenceListing C) letter
  rw [← (erasedBundle C p b).vertices_ok, ACGFiniteEnumerationSize.programStateList_length] at hm
  change _ ≤ 55 * (2 * p.store.next) * volume C + 2 at hm
  nlinarith

theorem entries_mass {letter : Fin n → P → Bool} (b : Bundle C p letter)
    (es : List (Entry (Vertex C p))) (he : es.map Entry.value = b.vertices) :
    (es.map (fun e => (OriginEnumeration.successorList C (MaskProgram.erased p)
      (ConcreteModel.referenceListing C) letter (erase C p e.value)).length)).sum =
      OriginSize.rowMass C (MaskProgram.erased p) (ConcreteModel.referenceListing C) letter
        (erasedBundle C p b).vertices := by
  change _ = OriginSize.rowMass _ _ _ _ (b.vertices.map (erase C p))
  rw [← he]
  simp only [OriginSize.rowMass, OriginSize.listWeight, List.map_map, Function.comp_def]

def edgeBudget (a : Nat) (d : PositionDirectory.Prices) : Nat :=
    ConcreteResponses.rowBudget a d + 20

variable {raw : TransitionDirectory.Raw (Fin n) a n}
variable (h : TransitionDirectoryCGS.Represents C raw) (model : ConcreteModel.Table raw)

def recordTimed (d : PositionDirectory.Prices) {letter : Fin n → P → Bool}
    (b : Bundle C p letter) (t : Terminals C p b) (e : Entry (Vertex C p)) :
      List (Nat × Nat) × Nat :=
  let r := remainingTimed C p h model d b t e.value
  let m := mapTimed 1 (fun j => (e.address, j)) r.1
  match e.parentRef with
  | none => (m.1, r.2 + m.2 + 4)
  | some (i, _) => ((i, e.address) :: m.1, r.2 + m.2 + 4)

theorem recordTimed_value (d : PositionDirectory.Prices) {letter : Fin n → P → Bool}
    (b : Bundle C p letter) (t : Terminals C p b) (e : Entry (Vertex C p)) :
    (recordTimed C p h model d b t e).1 = parentPairs C p e ++
      (remainingTimed C p h model d b t e.value).1.map (fun j => (e.address, j)) := by
  cases hp : e.parentRef <;> simp [recordTimed, parentPairs, hp, mapTimed_value]

theorem recordTimed_refines (d : PositionDirectory.Prices) (c : OriginEdgeTargets.Prices)
    {letter : Fin n → P → Bool} (b : Bundle C p letter) (t : Terminals C p b)
    (e : Entry (Vertex C p)) :
    (recordTimed C p h model d b t e).1 =
      (OriginIndexedEdges.recordTimed C (MaskProgram.erased p) c (erasedBundle C p b)
        (erasedTerminals C p t) (mapEntry (erase C p) e)).1 := by
  rw [recordTimed_value, OriginIndexedEdges.recordTimed_value,
    remainingTimed_refines C p h model d c b t e.value]
  cases hp : e.parentRef <;>
    simp [parentPairs, OriginIndexedEdges.parentPairs, mapEntry, hp, mapRef]

theorem recordTimed_length (d : PositionDirectory.Prices) {letter : Fin n → P → Bool}
    (b : Bundle C p letter) (t : Terminals C p b) (e : Entry (Vertex C p)) :
    (recordTimed C p h model d b t e).1.length ≤
      2 * (OriginEnumeration.successorList C (MaskProgram.erased p)
        (ConcreteModel.referenceListing C) letter (erase C p e.value)).length := by
  have hl := OriginEdgeTargets.remaining_length_le C (MaskProgram.erased p)
    (ConcreteModel.referenceListing C) letter (erase C p e.value)
  have hp := OriginEdgeTargets.successor_length_pos C (MaskProgram.erased p)
    (ConcreteModel.referenceListing C) letter (erase C p e.value)
  cases hr : e.parentRef <;>
    simp only [recordTimed, hr, mapTimed_value, List.length_map, List.length_cons,
      remainingTimed_length] <;> omega

theorem recordTimed_bound (d : PositionDirectory.Prices) {letter : Fin n → P → Bool}
    (b : Bundle C p letter) (t : Terminals C p b) (e : Entry (Vertex C p)) :
    (recordTimed C p h model d b t e).2 + 3 * (recordTimed C p h model d b t e).1.length + 4 ≤
      edgeBudget a d * (OriginEnumeration.successorList C (MaskProgram.erased p)
        (ConcreteModel.referenceListing C) letter (erase C p e.value)).length := by
  have hc := remainingTimed_bound C p h model d b t e.value
  have hl := OriginEdgeTargets.remaining_length_le C (MaskProgram.erased p)
    (ConcreteModel.referenceListing C) letter (erase C p e.value)
  have hp := OriginEdgeTargets.successor_length_pos C (MaskProgram.erased p)
    (ConcreteModel.referenceListing C) letter (erase C p e.value)
  have hm := Nat.mul_le_mul_left (ConcreteResponses.rowBudget a d) hl
  cases hr : e.parentRef <;>
    simp only [recordTimed, hr, mapTimed_cost, mapTimed_value, List.length_map,
      List.length_cons, remainingTimed_length, edgeBudget] <;> nlinarith

def buildTimed (d : PositionDirectory.Prices) {letter : Fin n → P → Bool}
    (b : Bundle C p letter) (es : List (Entry (Vertex C p))) : List (Nat × Nat) × Nat :=
  let t := terminalsTimed C p b
  let r := flatMapTimed (recordTimed C p h model d b t.1) es
  (r.1, t.2 + r.2 + 2)

theorem buildTimed_refines (d : PositionDirectory.Prices) (c : OriginEdgeTargets.Prices)
    {letter : Fin n → P → Bool} (b : Bundle C p letter) (es : List (Entry (Vertex C p))) :
    (buildTimed C p h model d b es).1 =
      (OriginIndexedEdges.buildTimed C (MaskProgram.erased p) c (erasedBundle C p b)
        (es.map (mapEntry (erase C p)))).1 := by
  have ht : erasedTerminals C p (terminalsTimed C p b).1 =
      (OriginEdgeTargets.terminalsTimed C (MaskProgram.erased p) (erasedBundle C p b)).1 :=
    congrArg Prod.fst (terminalsTimed_refines C p b)
  simp only [buildTimed, OriginIndexedEdges.buildTimed, flatMapTimed_value, List.flatMap_map]
  apply congrArg (fun f : Entry (Vertex C p) → List (Nat × Nat) => es.flatMap f)
  funext e
  rw [recordTimed_refines C p h model d c b (terminalsTimed C p b).1 e, ht]

/-- The reference edge list is independent of the chosen operation prices. -/
private def referencePrices : OriginEdgeTargets.Prices where
  preparation := {
    vertices := {
      base := { arrays := ⟨1, 1, 1⟩, support := ⟨1, 1, 1, 1, 1⟩, member := 1, moves := 1 }
      supportEq := 1
      atomEq := 1 }
    directory := ⟨1, 1, 1, 1⟩ }
  tag := 1
  moves := 1
  flip := 1
  combine := 1
  transition := 1

theorem buildTimed_correspondence (d : PositionDirectory.Prices) {letter : Fin n → P → Bool}
    (b : Bundle C p letter) (es : List (Entry (Vertex C p))) (hg : Good C p b es) (i j : Nat) :
    (i, j) ∈ (buildTimed C p h model d b es).1 ↔ AtEdge C p b i j := by
  rw [buildTimed_refines C p h model d referencePrices b es]
  have he := OriginIndexedEdges.buildTimed_correspondence C (MaskProgram.erased p) referencePrices
    (erasedBundle C p b) (es.map (mapEntry (erase C p))) hg i j
  simpa only [AtEdge, OriginIndexedEdges.AtEdge, erasedBundle, List.getElem?_map] using he

theorem buildTimed_length (d : PositionDirectory.Prices) {letter : Fin n → P → Bool}
    (b : Bundle C p letter) (es : List (Entry (Vertex C p))) (he : es.map Entry.value =
      b.vertices) :
    (buildTimed C p h model d b es).1.length ≤
      2 * OriginSize.rowMass C (MaskProgram.erased p) (ConcreteModel.referenceListing C) letter
        (erasedBundle C p b).vertices := by
  have hh := PreparedOrigin.flatMap_weighted_length
    (recordTimed C p h model d b (terminalsTimed C p b).1) es
    (fun e => (OriginEnumeration.successorList C (MaskProgram.erased p)
      (ConcreteModel.referenceListing C) letter (erase C p e.value)).length) 2
    (fun e _ => recordTimed_length C p h model d b _ e)
  rw [entries_mass C p b es he] at hh
  exact hh

theorem buildTimed_bound (d : PositionDirectory.Prices) {letter : Fin n → P → Bool}
    (b : Bundle C p letter) (es : List (Entry (Vertex C p))) (he : es.map Entry.value =
      b.vertices) :
    (buildTimed C p h model d b es).2 ≤
      7 + 3 * b.vertices.length + edgeBudget a d *
        OriginSize.rowMass C (MaskProgram.erased p) (ConcreteModel.referenceListing C) letter
          (erasedBundle C p b).vertices := by
  have hh := PreparedOrigin.flatMap_weighted_cost
    (recordTimed C p h model d b (terminalsTimed C p b).1) es
    (fun e => (OriginEnumeration.successorList C (MaskProgram.erased p)
      (ConcreteModel.referenceListing C) letter (erase C p e.value)).length) (edgeBudget a d)
    (fun e _ => recordTimed_bound C p h model d b _ e)
  rw [entries_mass C p b es he] at hh
  simp only [buildTimed, terminalsTimed_cost]
  omega

theorem prepared_good (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
    (equal : Nat) (d : PositionDirectory.Prices) (tagPrice : Nat) (read : Fin n → P → Bool × Nat) :
    let x := ConcreteDirectories.prepareTimed C p h model c keyPrices equal d tagPrice read
    Good C p x.1.1 x.1.2 := by
  let x := ConcreteDirectories.prepareTimed C p h model c keyPrices equal d tagPrice read
  change OriginIndexedEdges.Good C (MaskProgram.erased p) (erasedBundle C p x.1.1)
    (x.1.2.map (mapEntry (erase C p)))
  refine ⟨?_, ?_⟩
  · have hv : x.1.2.map Entry.value = x.1.1.vertices :=
      ConcreteDirectories.prepareTimed_erase C p h model c keyPrices equal d tagPrice read
    change (x.1.2.map (mapEntry (erase C p))).map Entry.value = x.1.1.vertices.map (erase C p)
    rw [← hv, List.map_map, List.map_map]
    rfl
  · intro e he
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
    have hs := ConcreteDirectories.prepareTimed_parent_spec C p h model c
      keyPrices equal d tagPrice read v hv
    refine ⟨?_, ?_, ?_⟩
    · simpa only [erasedBundle, mapEntry, List.getElem?_map, Option.map_some] using
        congrArg (Option.map (erase C p)) hs.1
    · simpa only [mapEntry, Option.map_map, mapRef, Function.comp_def] using hs.2.1
    · intro i w hw
      cases hr : v.parentRef with
      | none => simp [mapEntry, hr] at hw
      | some pair =>
          obtain ⟨j, u⟩ := pair
          have hh : j = i ∧ erase C p u = w := by
            simpa only [mapEntry, hr, Option.map_some, mapRef, Option.some.injEq,
              Prod.mk.injEq] using hw
          rcases hh with ⟨hji, huw⟩
          subst i
          subst w
          have hu := (hs.2.2 j u hr).2.1
          simpa only [erasedBundle, List.getElem?_map, Option.map_some] using
            congrArg (Option.map (erase C p)) hu

def prepareTimed (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
    (equal : Nat) (d : PositionDirectory.Prices) (tagPrice : Nat) (read : Fin n → P → Bool × Nat) :
    (Bundle C p (fun s x => (read s x).1) × List (Nat × Nat)) × Nat :=
  let x := ConcreteDirectories.prepareTimed C p h model c keyPrices equal d tagPrice read
  let es := buildTimed C p h model d x.1.1 x.1.2
  ((x.1.1, es.1), x.2 + es.2 + 1)

theorem prepareTimed_vertices (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
    (equal : Nat) (d : PositionDirectory.Prices) (tagPrice : Nat) (read : Fin n → P → Bool × Nat) :
    (prepareTimed C p h model c keyPrices equal d tagPrice read).1.1.vertices.map (erase C p) =
      OriginCanonical.vertices C (MaskProgram.erased p) (ConcreteModel.referenceListing C)
        (fun s x => (read s x).1) :=
  (prepareTimed C p h model c keyPrices equal d tagPrice read).1.1.vertices_ok

/-- A pair occurs in the emitted edge list exactly when its endpoints satisfy the indexed
edge relation. -/
theorem prepareTimed_correspondence (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
    (equal : Nat) (d : PositionDirectory.Prices) (tagPrice : Nat) (read : Fin n → P → Bool × Nat)
    (i j : Nat) :
    (i, j) ∈ (prepareTimed C p h model c keyPrices equal d tagPrice read).1.2 ↔
      AtEdge C p (prepareTimed C p h model c keyPrices equal d tagPrice read).1.1 i j :=
  buildTimed_correspondence C p h model d _ _ (prepared_good C p h model c
    keyPrices equal d tagPrice read) i j

theorem prepareTimed_endpoints (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
    (equal : Nat) (d : PositionDirectory.Prices) (tagPrice : Nat) (read : Fin n → P → Bool × Nat)
    (i j : Nat) (he : (i, j) ∈ (prepareTimed C p h model c keyPrices equal d tagPrice read).1.2) :
    i < (prepareTimed C p h model c keyPrices equal d tagPrice read).1.1.vertices.length ∧
      j < (prepareTimed C p h model c keyPrices equal d tagPrice read).1.1.vertices.length := by
  obtain ⟨v, w, hi, hj, _⟩ := (prepareTimed_correspondence C p h model c
    keyPrices equal d tagPrice read i j).mp he
  rw [← List.getElem?_map] at hi hj
  obtain ⟨hbi, _⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hbj, _⟩ := List.getElem?_eq_some_iff.mp hj
  simpa only [List.length_map] using And.intro hbi hbj

theorem prepareTimed_length (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
    (equal : Nat) (d : PositionDirectory.Prices) (tagPrice : Nat) (read : Fin n → P → Bool × Nat) :
    (prepareTimed C p h model c keyPrices equal d tagPrice read).1.2.length ≤
      220 * p.store.next * volume C + 4 := by
  have hb := buildTimed_length C p h model d _ _
    (ConcreteDirectories.prepareTimed_erase C p h model c keyPrices equal d tagPrice read)
  have hm := bundle_mass C p
    (ConcreteDirectories.prepareTimed C p h model c keyPrices equal d tagPrice read).1.1
  change (buildTimed C p h model d _ _).1.length ≤ _
  nlinarith

def blockBudget (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
    (equal a k : Nat) (d : PositionDirectory.Prices) (tagPrice : Nat) : Nat :=
  ConcreteDirectories.blockBudget c keyPrices equal a k d tagPrice + 69 + 55 * edgeBudget a d

theorem prepareTimed_bound (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
    (equal : Nat) (d : PositionDirectory.Prices) (tagPrice : Nat) (read : Fin n → P → Bool × Nat)
    (k : Nat) (hk : ∀ s x, (read s x).2 ≤ k) :
    (prepareTimed C p h model c keyPrices equal d tagPrice read).2 ≤
      35 + 2 * (PositionDirectory.scanUnit d + ParentOffsets.scanUnit
        tagPrice) + 2 * edgeBudget a d +
        (c.reserveCell + c.push + 19) * p.store.next +
        (10 + blockBudget c keyPrices equal a k d tagPrice * (2 * p.store.next)) * volume C := by
  have hp := ConcreteDirectories.prepareTimed_bound C p h model c keyPrices
    equal d tagPrice read k hk
  have hb := buildTimed_bound C p h model d _ _
    (ConcreteDirectories.prepareTimed_erase C p h model c keyPrices equal d tagPrice read)
  have hl : (ConcreteDirectories.prepareTimed C p h model c keyPrices equal d
    tagPrice read).1.1.vertices.length ≤
      46 * p.store.next * volume C + 2 := ConcreteVertices.verticesTimed_length
        C p h model c keyPrices equal read
  have hm := Nat.mul_le_mul_left (edgeBudget a d) (bundle_mass C p
    (ConcreteDirectories.prepareTimed C p h model c keyPrices equal d tagPrice read).1.1)
  simp only [prepareTimed, blockBudget]
  nlinarith

theorem compiled_prepareTimed_length (f : Input P (Mask a))
    (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
    (equal : Nat) (d : PositionDirectory.Prices) (tagPrice : Nat) (read : Fin n → P → Bool × Nat) :
    (prepareTimed C (compileInput f) h model c keyPrices equal d tagPrice read).1.2.length ≤
      440 * inputNodeCount f * volume C + 4 := by
  have hl := prepareTimed_length C (compileInput f) h model c keyPrices equal d tagPrice read
  have hs := compileInput_linear_states f
  have hr : (compileInput f).store.next ≤ 2 * inputNodeCount f := by omega
  have hm := Nat.mul_le_mul_right (volume C) (Nat.mul_le_mul_left 220 hr)
  nlinarith

theorem compiled_prepareTimed_bound (f : Input P (Mask a))
    (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
    (equal : Nat) (d : PositionDirectory.Prices) (tagPrice : Nat) (read : Fin n → P → Bool × Nat)
    (k : Nat) (hk : ∀ s x, (read s x).2 ≤ k) :
    (prepareTimed C (compileInput f) h model c keyPrices equal d tagPrice read).2 ≤
      35 + 2 * (PositionDirectory.scanUnit d + ParentOffsets.scanUnit
        tagPrice) + 2 * edgeBudget a d +
        (2 * (c.reserveCell + c.push + 19) + 10 +
          4 * blockBudget c keyPrices equal a k d tagPrice) * inputNodeCount f * volume C := by
  have hc := prepareTimed_bound C (compileInput f) h model c keyPrices equal d tagPrice read k hk
  have hs := compileInput_linear_states f
  have hr : (compileInput f).store.next ≤ 2 * inputNodeCount f := by omega
  have hmr := Nat.mul_le_mul_left (c.reserveCell + c.push + 19) hr
  have hmq := Nat.mul_le_mul_right (volume C)
    (Nat.add_le_add_left (Nat.mul_le_mul_left (blockBudget c keyPrices equal a k d tagPrice) hs) 10)
  have hN := inputNodeCount_pos f
  have hT := one_le_volume C
  have hpp := Nat.mul_le_mul_left
    ((c.reserveCell + c.push + 19) * (2 * inputNodeCount f)) hT
  have ht := Nat.mul_le_mul_right (volume C) (Nat.mul_le_mul_left 10 hN)
  simp only [Nat.mul_one] at hpp ht
  nlinarith

end ATLWeakGames.ConcreteEdges
