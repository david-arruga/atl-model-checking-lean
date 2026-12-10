import Path2.OriginEdgeTargets

/-! Complete indexed edge-list emission. Structural links come from the actual
parent scan; all other destinations use the constructed direct state directory
or counted terminal offsets. No runtime vertex search/decoder is used. The list
is not yet grouped into adjacency rows. All prices count source operations.
-/
namespace Path2.OriginIndexedEdges

open ATLExecutable ACGFiniteEnumeration ACGFiniteMoveVolume ACGFiniteListCost
  ACGFinitePreparationPrimitives OriginArena ParentOffsets OriginEdgeTargets

variable {P Agt : Type} {n : Nat}
variable (C : CGS P Agt (Fin n)) (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt]

def parentPairs (e : Entry (Vertex C p)) : List (Nat × Nat) :=
  match e.parentRef with
  | none => []
  | some (i, _) => [(i, e.address)]

def recordTimed (c : Prices) {E : Listing C} {letter : Fin n → P → Bool}
    (b : OriginStateDirectory.Bundle C p E letter) (t : Terminals C p b)
    (e : Entry (Vertex C p)) : List (Nat × Nat) × Nat :=
  let r := remainingTimed C p c b t e.value
  let m := mapTimed 1 (fun j => (e.address, j)) r.1
  match e.parentRef with
  | none => (m.1, r.2 + m.2 + 4)
  | some (i, _) => ((i, e.address) :: m.1, r.2 + m.2 + 4)

theorem recordTimed_value (c : Prices) {E : Listing C} {letter : Fin n → P → Bool}
    (b : OriginStateDirectory.Bundle C p E letter) (t : Terminals C p b)
    (e : Entry (Vertex C p)) :
    (recordTimed C p c b t e).1 = parentPairs C p e ++
      (remainingTimed C p c b t e.value).1.map (fun j => (e.address, j)) := by
  cases h : e.parentRef <;> simp [recordTimed, parentPairs, h, mapTimed_value]

def edgeBudget (c : Prices) : Nat := rowBudget c + 20

theorem recordTimed_bound (c : Prices) {E : Listing C} {letter : Fin n → P → Bool}
    (b : OriginStateDirectory.Bundle C p E letter) (t : Terminals C p b)
    (e : Entry (Vertex C p)) :
    (recordTimed C p c b t e).2 + 3 * (recordTimed C p c b t e).1.length + 4 ≤
      edgeBudget c * (OriginEnumeration.successorList C p E letter e.value).length := by
  have hc := remainingTimed_bound C p c b t e.value
  have hl := remaining_length_le C p E letter e.value
  have hp := successor_length_pos C p E letter e.value
  have hm := Nat.mul_le_mul_left (rowBudget c) hl
  cases h : e.parentRef <;>
    simp only [recordTimed, h, mapTimed_cost, mapTimed_value, List.length_map,
      List.length_cons, remainingTimed_length, edgeBudget] <;> nlinarith

def Good {E : Listing C} {letter : Fin n → P → Bool}
    (b : OriginStateDirectory.Bundle C p E letter) (es : List (Entry (Vertex C p))) : Prop :=
  es.map Entry.value = b.vertices ∧
    ∀ e ∈ es, b.vertices[e.address]? = some e.value ∧
      e.parentRef.map Prod.snd = OriginParentOffsets.parentVertex C p e.value ∧
      ∀ i v, e.parentRef = some (i, v) → b.vertices[i]? = some v

theorem prepared_good (c : Prices) (E : Listing C) (letter : Fin n → P → Bool) :
    let a := OriginParentOffsets.prepareTimed C p c.preparation c.tag E letter
    Good C p a.1.1 a.1.2 := by
  refine ⟨OriginParentOffsets.prepareTimed_erase C p c.preparation c.tag E letter, ?_⟩
  intro e he
  have h := OriginParentOffsets.prepareTimed_parent_spec C p c.preparation c.tag E letter e he
  rw [OriginParentOffsets.prepareTimed_vertices]
  exact ⟨h.1, h.2.1, fun i v hv => (h.2.2 i v hv).2.1⟩

theorem entry_valid {E : Listing C} {letter : Fin n → P → Bool}
    (b : OriginStateDirectory.Bundle C p E letter) (es : List (Entry (Vertex C p)))
    (hg : Good C p b es) (e : Entry (Vertex C p)) (he : e ∈ es) :
    Valid C p letter e.value := by
  apply (OriginCanonical.mem_vertices_iff_valid C p E letter _).mp
  rw [← b.vertices_ok, ← hg.1]
  exact List.mem_map.mpr ⟨e, he, rfl⟩

theorem entries_cover {E : Listing C} {letter : Fin n → P → Bool}
    (b : OriginStateDirectory.Bundle C p E letter) (es : List (Entry (Vertex C p)))
    (hg : Good C p b es) (v : Vertex C p) (hv : Valid C p letter v) :
    ∃ e ∈ es, e.value = v := by
  have hm := (OriginCanonical.mem_vertices_iff_valid C p E letter v).mpr hv
  rw [← b.vertices_ok, ← hg.1] at hm
  exact List.mem_map.mp hm

def AtEdge {E : Listing C} {letter : Fin n → P → Bool}
    (b : OriginStateDirectory.Bundle C p E letter) (i j : Nat) : Prop :=
  ∃ v w, b.vertices[i]? = some v ∧ b.vertices[j]? = some w ∧ Edge C p letter v w

theorem recordTimed_sound (c : Prices) {E : Listing C} {letter : Fin n → P → Bool}
    (b : OriginStateDirectory.Bundle C p E letter) (t : Terminals C p b)
    (es : List (Entry (Vertex C p))) (hg : Good C p b es)
    (e : Entry (Vertex C p)) (he : e ∈ es) (i j : Nat)
    (h : (i, j) ∈ (recordTimed C p c b t e).1) : AtEdge C p b i j := by
  have hs := hg.2 e he
  have hv := entry_valid C p b es hg e he
  rw [recordTimed_value] at h
  rcases List.mem_append.mp h with h | h
  · cases hp : e.parentRef with
    | none => simp [parentPairs, hp] at h
    | some pair =>
        obtain ⟨k, v⟩ := pair
        have heq : (i, j) = (k, e.address) := by simpa [parentPairs, hp] using h
        have hpar : OriginParentOffsets.parentVertex C p e.value = some v := by
          simpa [hp] using hs.2.1.symm
        rcases Prod.mk.inj heq with ⟨hi, hj⟩
        subst i
        subst j
        exact ⟨v, e.value, hs.2.2 k v hp, hs.1,
          OriginParentOffsets.parentVertex_edge C p letter v e.value hv hpar⟩
  · obtain ⟨k, hk, heq⟩ := List.mem_map.mp h
    obtain ⟨w, hw, hkw⟩ := remainingTimed_sound C p c b t e.value k hk
    cases heq
    exact ⟨e.value, w, hs.1, hkw, OriginEnumeration.successorList_edge C p E letter
      e.value hv (remaining_subset C p E letter e.value w hw)⟩

theorem records_complete (c : Prices) {E : Listing C} {letter : Fin n → P → Bool}
    (b : OriginStateDirectory.Bundle C p E letter) (t : Terminals C p b)
    (es : List (Entry (Vertex C p))) (hg : Good C p b es) (i j : Nat)
    (h : AtEdge C p b i j) :
    (i, j) ∈ es.flatMap (fun e => (recordTimed C p c b t e).1) := by
  obtain ⟨v, w, hi, hj, hed⟩ := h
  have hn : b.vertices.Nodup := by
    rw [b.vertices_ok]; exact OriginCanonical.vertices_nodup C p E letter
  rcases edge_split C p E letter hed with hp | hr
  · obtain ⟨e, he, hew⟩ := entries_cover C p b es hg w (edge_target_valid C p letter hed)
    have hs := hg.2 e he
    have hm : e.parentRef.map Prod.snd = some v := by rw [hs.2.1, hew, hp]
    have haddr : e.address = j := lookup_unique b.vertices hn _ _ w (hew ▸ hs.1) hj
    cases hpar : e.parentRef with
    | none => simp [hpar] at hm
    | some pair =>
        obtain ⟨k, u⟩ := pair
        have hu : u = v := by simpa [hpar] using hm
        subst u
        have hk : k = i := lookup_unique b.vertices hn _ _ v (hs.2.2 k v hpar) hi
        apply List.mem_flatMap.mpr
        refine ⟨e, he, ?_⟩
        rw [recordTimed_value]
        apply List.mem_append_left
        simp [parentPairs, hpar, hk, haddr]
  · obtain ⟨e, he, hev⟩ := entries_cover C p b es hg v (edge_source_valid C p letter hed)
    have hs := hg.2 e he
    have haddr : e.address = i := lookup_unique b.vertices hn _ _ v (hev ▸ hs.1) hi
    obtain ⟨k, hk, hkw⟩ := remainingTimed_complete C p c b t v w hr
    have hkj : k = j := lookup_unique b.vertices hn _ _ w hkw hj
    apply List.mem_flatMap.mpr
    refine ⟨e, he, ?_⟩
    rw [recordTimed_value]
    apply List.mem_append_right
    apply List.mem_map.mpr
    exact ⟨k, by simpa [hev] using hk, by simp [haddr, hkj]⟩

def buildTimed (c : Prices) {E : Listing C} {letter : Fin n → P → Bool}
    (b : OriginStateDirectory.Bundle C p E letter) (es : List (Entry (Vertex C p))) :
    List (Nat × Nat) × Nat :=
  let t := terminalsTimed C p b
  let r := flatMapTimed (recordTimed C p c b t.1) es
  (r.1, t.2 + r.2 + 2)

theorem buildTimed_correspondence (c : Prices) {E : Listing C} {letter : Fin n → P → Bool}
    (b : OriginStateDirectory.Bundle C p E letter) (es : List (Entry (Vertex C p)))
    (hg : Good C p b es) (i j : Nat) :
    (i, j) ∈ (buildTimed C p c b es).1 ↔ AtEdge C p b i j := by
  simp only [buildTimed, flatMapTimed_value]
  constructor
  · intro h
    obtain ⟨e, he, hrow⟩ := List.mem_flatMap.mp h
    exact recordTimed_sound C p c b _ es hg e he i j hrow
  · exact records_complete C p c b _ es hg i j

theorem buildTimed_bound (c : Prices) {E : Listing C} {letter : Fin n → P → Bool}
    (b : OriginStateDirectory.Bundle C p E letter) (es : List (Entry (Vertex C p)))
    (herase : es.map Entry.value = b.vertices) :
    (buildTimed C p c b es).2 ≤
      7 + 3 * b.vertices.length + edgeBudget c * OriginSize.rowMass C p E letter b.vertices := by
  have h := PreparedOrigin.flatMap_weighted_cost
    (recordTimed C p c b (terminalsTimed C p b).1) es
    (fun e => (OriginEnumeration.successorList C p E letter e.value).length) (edgeBudget c)
    (fun e _ => recordTimed_bound C p c b _ e)
  have hw : (es.map (fun e => (OriginEnumeration.successorList C p E letter e.value).length)).sum =
      OriginSize.rowMass C p E letter b.vertices := by
    rw [← herase]
    simp only [OriginSize.rowMass, OriginSize.listWeight, List.map_map, Function.comp_def]
  rw [hw] at h
  simp only [buildTimed, terminalsTimed_cost]
  omega

def prepareTimed (c : Prices) (E : Listing C) (letter : Fin n → P → Bool) :
    (OriginStateDirectory.Bundle C p E letter × List (Nat × Nat)) × Nat :=
  let a := OriginParentOffsets.prepareTimed C p c.preparation c.tag E letter
  let r := buildTimed C p c a.1.1 a.1.2
  ((a.1.1, r.1), a.2 + r.2 + 1)

theorem prepareTimed_vertices (c : Prices) (E : Listing C) (letter : Fin n → P → Bool) :
    (prepareTimed C p c E letter).1.1.vertices = OriginCanonical.vertices C p E letter :=
  OriginParentOffsets.prepareTimed_vertices C p c.preparation c.tag E letter

theorem prepareTimed_correspondence (c : Prices) (E : Listing C) (letter : Fin n → P → Bool)
    (i j : Nat) :
    (i, j) ∈ (prepareTimed C p c E letter).1.2 ↔
      AtEdge C p (prepareTimed C p c E letter).1.1 i j :=
  buildTimed_correspondence C p c _ _ (prepared_good C p c E letter) i j

theorem prepareTimed_endpoints (c : Prices) (E : Listing C) (letter : Fin n → P → Bool)
    (i j : Nat) (h : (i, j) ∈ (prepareTimed C p c E letter).1.2) :
    i < (prepareTimed C p c E letter).1.1.vertices.length ∧
      j < (prepareTimed C p c E letter).1.1.vertices.length := by
  obtain ⟨v, w, hi, hj, _⟩ := (prepareTimed_correspondence C p c E letter i j).mp h
  obtain ⟨hbi, _⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hbj, _⟩ := List.getElem?_eq_some_iff.mp hj
  exact ⟨hbi, hbj⟩

def blockBudget (c : Prices) : Nat :=
  OriginParentOffsets.blockBudget c.preparation c.tag + 69 + 55 * edgeBudget c

theorem prepareTimed_bound (c : Prices) (E : Listing C) (letter : Fin n → P → Bool) :
    (prepareTimed C p c E letter).2 ≤
      34 + 2 * PositionDirectory.scanUnit c.preparation.directory + 2 * scanUnit c.tag +
        2 * edgeBudget c +
        (c.preparation.vertices.base.arrays.reserveCell + c.preparation.vertices.base.arrays.push + 19) *
          p.store.next +
        (5 + blockBudget c * (programStateList p).length) * moveVolume C E := by
  have hp := OriginParentOffsets.prepareTimed_bound C p c.preparation c.tag E letter
  have hb := buildTimed_bound C p c _ _
    (OriginParentOffsets.prepareTimed_erase C p c.preparation c.tag E letter)
  rw [OriginParentOffsets.prepareTimed_vertices] at hb
  have hl := CanonicalConstruction.verticesTimed_length C p c.preparation.vertices E letter
  rw [CanonicalConstruction.verticesTimed_value] at hl
  have hm := Nat.mul_le_mul_left (edgeBudget c) (OriginEdgeMass.vertices_mass C p E letter)
  simp only [prepareTimed, blockBudget]
  nlinarith

theorem compiled_prepareTimed_linear (c : Prices) (f : Input P (CoalitionCode Agt))
    (E : Listing C) (letter : Fin n → P → Bool) :
    (prepareTimed C (compileInput f) c E letter).2 ≤
      34 + 2 * PositionDirectory.scanUnit c.preparation.directory + 2 * scanUnit c.tag +
        2 * edgeBudget c +
        (2 * (c.preparation.vertices.base.arrays.reserveCell + c.preparation.vertices.base.arrays.push + 19) +
          5 + 4 * blockBudget c) * inputNodeCount f * moveVolume C E := by
  have h := prepareTimed_bound C (compileInput f) c E letter
  rw [ACGFiniteEnumerationSize.programStateList_length] at h
  have hq := compileInput_linear_states f
  have hr : (compileInput f).store.next ≤ 2 * inputNodeCount f := by omega
  have hmr := Nat.mul_le_mul_left
    (c.preparation.vertices.base.arrays.reserveCell + c.preparation.vertices.base.arrays.push + 19) hr
  have hmq := Nat.mul_le_mul_right (moveVolume C E)
    (Nat.add_le_add_left (Nat.mul_le_mul_left (blockBudget c) hq) 5)
  have hN := inputNodeCount_pos f
  have hT := OriginOccurrenceIndex.one_le_moveVolume C E
  have hp := Nat.mul_le_mul_left
    ((c.preparation.vertices.base.arrays.reserveCell + c.preparation.vertices.base.arrays.push + 19) *
      (2 * inputNodeCount f)) hT
  have ht := Nat.mul_le_mul_right (moveVolume C E) (Nat.mul_le_mul_left 5 hN)
  simp only [Nat.mul_one] at hp ht
  nlinarith

end Path2.OriginIndexedEdges
