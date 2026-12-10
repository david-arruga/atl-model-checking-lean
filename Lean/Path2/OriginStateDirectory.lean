import Path2.PositionDirectory

/-!
An actual state-block directory for CGSs whose states are represented as Fin n.
The Listing may use any complete no-duplicate order: arithmetic keys identify
cells, while the scan records the true positions in the canonical output.

Construction calls the counted canonical constructor, initializes the array
and scans its returned vertex list exactly once. A query computes one key and
reads one array cell. Option.get is justified by stored proof fields; neither
choice, list search nor a completed-position oracle supplies runtime indices.
Dense-state conversion, auxiliary child offsets and edge rows remain separate.
-/
namespace Path2.OriginStateDirectory

open ATLExecutable ACGFiniteEnumeration ACGFiniteMoveVolume OriginArena

structure Prices where
  vertices : CanonicalConstruction.Prices
  directory : PositionDirectory.Prices

variable {P Agt : Type} {n : Nat}
variable (C : CGS P Agt (Fin n)) (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt]

def slot (q : ProgramState p) (s : Fin n) : Fin (n * (2 * p.store.next)) :=
  ⟨CanonicalIndex.blockSlot p s q, CanonicalIndex.blockSlot_lt p s q⟩

def vertexKey : Vertex C p → Option (Fin (n * (2 * p.store.next)))
  | .state q s => some (slot p q s)
  | _ => none

theorem vertexKey_some (v : Vertex C p) (i : Fin (n * (2 * p.store.next))) :
    vertexKey C p v = some i ↔
      ∃ q s, v = .state q s ∧ slot p q s = i := by
  cases v <;> simp [vertexKey]

theorem vertexKey_reflects : PositionDirectory.Reflects (vertexKey C p) := by
  intro x y i hx hy
  obtain ⟨q, s, rfl, hq⟩ := (vertexKey_some C p x i).mp hx
  obtain ⟨r, t, rfl, hr⟩ := (vertexKey_some C p y i).mp hy
  have he := congrArg Fin.val (hq.trans hr.symm)
  have hst := CanonicalIndex.blockSlot_injective p s t q r he
  rcases hst with ⟨rfl, rfl⟩
  rfl

theorem states_length (E : Listing C) : E.states.length = n := by
  have hset : E.states.toFinset = (Finset.univ : Finset (Fin n)) := by
    ext s
    simp [E.states_complete s]
  calc
    E.states.length = E.states.toFinset.card :=
      (List.toFinset_card_of_nodup E.states_nodup).symm
    _ = n := by simp [hset]

theorem state_count_le_volume (E : Listing C) : n ≤ moveVolume C E := by
  simpa only [states_length C E] using states_length_le_moveVolume C E

theorem compiled_directory_cells_bound (f : Input P (CoalitionCode Agt)) (E : Listing C) :
    n * (2 * (compileInput f).store.next) ≤ 4 * inputNodeCount f * moveVolume C E := by
  have hq := Nat.mul_le_mul_left n (compileInput_linear_states f)
  have hs := Nat.mul_le_mul_left (4 * inputNodeCount f) (state_count_le_volume C E)
  nlinarith

theorem directory_lookup_spec (c : PositionDirectory.Prices) (E : Listing C)
    (letter : Fin n → P → Bool) (xs : List (Vertex C p))
    (hx : xs = OriginCanonical.vertices C p E letter) :
    ∀ q s, ∃ i,
      PositionDirectory.read
          (PositionDirectory.prepareTimed c (n * (2 * p.store.next)) (vertexKey C p) xs).1
          (slot p q s) = some i ∧
        i < xs.length ∧ xs[i]? = some (.state q s) := by
  intro q s
  have hm : Vertex.state q s ∈ xs := by
    rw [hx]
    exact (OriginCanonical.mem_vertices_iff_valid C p E letter _).mpr trivial
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hm
  have hn : xs.Nodup := by rw [hx]; exact OriginCanonical.vertices_nodup C p E letter
  have hk : vertexKey C p xs[i] = some (slot p q s) := by rw [he]; rfl
  have hr := PositionDirectory.prepareTimed_read_at c (n * (2 * p.store.next))
    (vertexKey C p) (vertexKey_reflects C p) xs hn ⟨i, hi⟩ (slot p q s) hk
  refine ⟨i, hr, hi, ?_⟩
  rw [List.getElem?_eq_getElem hi, he]

structure Bundle (E : Listing C) (letter : Fin n → P → Bool) where
  vertices : List (Vertex C p)
  directory : PositionDirectory.Directory (n * (2 * p.store.next))
  vertices_ok : vertices = OriginCanonical.vertices C p E letter
  lookup_ok : ∀ q s, ∃ i,
    PositionDirectory.read directory (slot p q s) = some i ∧
      i < vertices.length ∧ vertices[i]? = some (.state q s)

def prepareTimed (c : Prices) (E : Listing C) (letter : Fin n → P → Bool) :
    Bundle C p E letter × Nat :=
  let v := CanonicalConstruction.verticesTimed C p c.vertices E letter
  let d := PositionDirectory.prepareTimed c.directory (n * (2 * p.store.next)) (vertexKey C p) v.1
  (⟨v.1, d.1, CanonicalConstruction.verticesTimed_value C p c.vertices E letter,
      directory_lookup_spec C p c.directory E letter v.1
        (CanonicalConstruction.verticesTimed_value C p c.vertices E letter)⟩,
    v.2 + d.2 + 2)

theorem prepareTimed_vertices (c : Prices) (E : Listing C) (letter : Fin n → P → Bool) :
    (prepareTimed C p c E letter).1.vertices = OriginCanonical.vertices C p E letter :=
  (prepareTimed C p c E letter).1.vertices_ok

theorem prepareTimed_directory_size (c : Prices) (E : Listing C) (letter : Fin n → P → Bool) :
    (prepareTimed C p c E letter).1.directory.data.size = n * (2 * p.store.next) :=
  (prepareTimed C p c E letter).1.directory.size_ok

def stateOffset {E : Listing C} {letter : Fin n → P → Bool}
    (b : Bundle C p E letter) (q : ProgramState p) (s : Fin n) : Nat :=
  (PositionDirectory.read b.directory (slot p q s)).get (by
    obtain ⟨i, hi, _⟩ := b.lookup_ok q s
    simp [hi])

theorem stateOffset_spec {E : Listing C} {letter : Fin n → P → Bool}
    (b : Bundle C p E letter) (q : ProgramState p) (s : Fin n) :
    stateOffset C p b q s < b.vertices.length ∧
      b.vertices[stateOffset C p b q s]? = some (.state q s) := by
  obtain ⟨i, hi, hl, hv⟩ := b.lookup_ok q s
  have he : stateOffset C p b q s = i := by simp [stateOffset, hi]
  rw [he]
  exact ⟨hl, hv⟩

def stateIndex {E : Listing C} {letter : Fin n → P → Bool}
    (b : Bundle C p E letter) (q : ProgramState p) (s : Fin n) :
    CanonicalIndex.Index C p E letter :=
  ⟨stateOffset C p b q s, by
    rw [← b.vertices_ok]
    exact (stateOffset_spec C p b q s).1⟩

theorem stateIndex_decode {E : Listing C} {letter : Fin n → P → Bool}
    (b : Bundle C p E letter) (q : ProgramState p) (s : Fin n) :
    (CanonicalIndex.decode C p E letter (stateIndex C p b q s)).val = .state q s := by
  have hs := stateOffset_spec C p b q s
  rw [b.vertices_ok] at hs
  have he := hs.2
  rw [List.getElem?_eq_getElem hs.1] at he
  exact Option.some.inj he

/-- One key computation and one array read; the proof fields are erased. -/
def queryTimed (c : PositionDirectory.Prices) {E : Listing C} {letter : Fin n → P → Bool}
    (b : Bundle C p E letter) (q : ProgramState p) (s : Fin n) :
    CanonicalIndex.Index C p E letter × Nat :=
  (stateIndex C p b q s, c.key + c.read + 8)

theorem queryTimed_decode (c : PositionDirectory.Prices) {E : Listing C}
    {letter : Fin n → P → Bool} (b : Bundle C p E letter) (q : ProgramState p) (s : Fin n) :
    (CanonicalIndex.decode C p E letter (queryTimed C p c b q s).1).val = .state q s :=
  stateIndex_decode C p b q s

theorem queryTimed_cost (c : PositionDirectory.Prices) {E : Listing C}
    {letter : Fin n → P → Bool} (b : Bundle C p E letter) (q : ProgramState p) (s : Fin n) :
    (queryTimed C p c b q s).2 = c.key + c.read + 8 := rfl

def blockBudget (c : Prices) : Nat :=
  CanonicalConstruction.stateBudget c.vertices + 211 + c.directory.initCell +
    23 * PositionDirectory.scanUnit c.directory

theorem prepareTimed_bound (c : Prices) (E : Listing C) (letter : Fin n → P → Bool) :
    (prepareTimed C p c E letter).2 ≤
      17 + 2 * PositionDirectory.scanUnit c.directory +
        (c.vertices.base.arrays.reserveCell + c.vertices.base.arrays.push + 19) * p.store.next +
        (5 + blockBudget c * (programStateList p).length) * moveVolume C E := by
  have hc := CanonicalConstruction.verticesTimed_bound C p c.vertices E letter
  have hl := CanonicalConstruction.verticesTimed_length C p c.vertices E letter
  have hm := Nat.mul_le_mul_left (PositionDirectory.scanUnit c.directory) hl
  have ha := Nat.mul_le_mul_left c.directory.initCell
    (Nat.mul_le_mul_right (2 * p.store.next) (state_count_le_volume C E))
  rw [ACGFiniteEnumerationSize.programStateList_length] at hc hm ⊢
  simp only [prepareTimed, PositionDirectory.prepareTimed_cost, blockBudget]
  nlinarith

theorem compiled_prepareTimed_linear (c : Prices) (f : Input P (CoalitionCode Agt))
    (E : Listing C) (letter : Fin n → P → Bool) :
    (prepareTimed C (compileInput f) c E letter).2 ≤
      17 + 2 * PositionDirectory.scanUnit c.directory +
        (2 * (c.vertices.base.arrays.reserveCell + c.vertices.base.arrays.push + 19) + 5 +
          4 * blockBudget c) * inputNodeCount f * moveVolume C E := by
  have h := prepareTimed_bound C (compileInput f) c E letter
  rw [ACGFiniteEnumerationSize.programStateList_length] at h
  have hq := compileInput_linear_states f
  have hr : (compileInput f).store.next ≤ 2 * inputNodeCount f := by omega
  have hmr := Nat.mul_le_mul_left (c.vertices.base.arrays.reserveCell + c.vertices.base.arrays.push + 19) hr
  have hmq := Nat.mul_le_mul_right (moveVolume C E)
    (Nat.add_le_add_left (Nat.mul_le_mul_left (blockBudget c) hq) 5)
  have hN := inputNodeCount_pos f
  have hT := OriginOccurrenceIndex.one_le_moveVolume C E
  have hp := Nat.mul_le_mul_left
    ((c.vertices.base.arrays.reserveCell + c.vertices.base.arrays.push + 19) * (2 * inputNodeCount f)) hT
  have ht := Nat.mul_le_mul_right (moveVolume C E) (Nat.mul_le_mul_left 5 hN)
  simp only [Nat.mul_one] at hp ht
  nlinarith

end Path2.OriginStateDirectory
