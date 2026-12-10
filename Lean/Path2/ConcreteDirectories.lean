import Path2.ConcreteVertices
import Path2.OriginParentOffsets

/-! Actual state-position and structural-parent directories over the concrete
vertex list. The constructor builds the vertices once, fills an array of state
offsets, and scans the same list for parent references. Semantic erasure and
reference scans occur only in proofs. Prices are abstract source-operation
prices; the prepared model and counted label reader are supplied. -/
namespace Path2.ConcreteDirectories
open ATLExecutable ACGExecutableTransition ACGFiniteEnumeration CoalitionProfile
open ConcreteVertices ParentOffsets

theorem position_scan_map {X Y : Type} {m : Nat} (c : PositionDirectory.Prices)
    (f : X → Y) (kx : X → Option (Fin m)) (ky : Y → Option (Fin m))
    (hk : ∀ x, ky (f x) = kx x) (d : PositionDirectory.Directory m)
    (base : Nat) (xs : List X) :
    PositionDirectory.scanTimed c ky d base (xs.map f) =
      PositionDirectory.scanTimed c kx d base xs := by
  induction xs generalizing d base with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, PositionDirectory.scanTimed, hk, ih]

theorem position_prepare_map {X Y : Type} {m : Nat} (c : PositionDirectory.Prices)
    (f : X → Y) (kx : X → Option (Fin m)) (ky : Y → Option (Fin m))
    (hk : ∀ x, ky (f x) = kx x) (xs : List X) :
    PositionDirectory.prepareTimed c m ky (xs.map f) =
      PositionDirectory.prepareTimed c m kx xs := by
  simp only [PositionDirectory.prepareTimed, position_scan_map c f kx ky hk]

/-- Proof-only transport of an address together with its payload. -/
def mapRef {X Y : Type} (f : X → Y) (r : Nat × X) : Nat × Y := (r.1, f r.2)

def mapEntry {X Y : Type} (f : X → Y) (e : Entry X) : Entry Y :=
  ⟨e.address, f e.value, e.parentRef.map (mapRef f)⟩

theorem parent_scan_map {X Y : Type} (tagPrice : Nat) (f : X → Y)
    (tx : X → Kind) (ty : Y → Kind) (ht : ∀ x, ty (f x) = tx x)
    (ctx : Context (Nat × X)) (base : Nat) (xs : List X) :
    (scanTimed tagPrice tx ctx base xs).1.map (mapEntry f) =
      (scanTimed tagPrice ty (mapContext (mapRef f) ctx) base (xs.map f)).1 := by
  induction xs generalizing ctx base with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, scanTimed, ht]
      change Entry.mk base (f x) ((parent ctx (tx x)).map (mapRef f)) ::
        ((scanTimed tagPrice tx (enter ctx (tx x) (base, x)) (base + 1) xs).1.map (mapEntry f)) = _
      rw [ih, enter_map, parent_map]
      rfl

variable {P : Type} {a n : Nat} (C : CGS P (Fin a) (Fin n))
variable (p : Program P (Mask a))

/-- Arithmetic on the concrete Program's allocation count; no erasure runs. -/
def slot (q : ProgramState p) (s : Fin n) : Fin (n * (2 * p.store.next)) :=
  ⟨s.val * (2 * p.store.next) + (2 * q.1.val + if q.2 then 1 else 0),
    CanonicalIndex.blockSlot_lt (MaskProgram.erased p) s q⟩

theorem slot_erasure (q : ProgramState p) (s : Fin n) :
    slot p q s = OriginStateDirectory.slot (MaskProgram.erased p) q s := rfl

def vertexKey : Vertex C p → Option (Fin (n * (2 * p.store.next)))
  | .atOrigin q s .state => some (slot p q s)
  | _ => none

theorem vertexKey_erasure (v : Vertex C p) :
    OriginStateDirectory.vertexKey C (MaskProgram.erased p) (erase C p v) = vertexKey C p v := by
  cases v with
  | top => rfl
  | bot => rfl
  | atOrigin q s v =>
      cases v with
      | state => rfl
      | support H => rfl
      | atom H x => rfl
      | choice H v => cases v <;> rfl

theorem erase_state_eq (v : Vertex C p) (q : ProgramState p) (s : Fin n)
    (he : erase C p v = .state q s) : v = .atOrigin q s .state := by
  cases v with
  | top => cases he
  | bot => cases he
  | atOrigin r t v =>
      cases v with
      | state => cases he; rfl
      | support H => cases he
      | atom H x => cases he
      | choice H v => cases v <;> cases he

theorem directory_erasure (c : PositionDirectory.Prices) (xs : List (Vertex C p)) :
    PositionDirectory.prepareTimed c (n * (2 * p.store.next)) (vertexKey C p) xs =
      PositionDirectory.prepareTimed c (n * (2 * p.store.next))
        (OriginStateDirectory.vertexKey C (MaskProgram.erased p)) (xs.map (erase C p)) :=
  (position_prepare_map c (erase C p) (vertexKey C p)
    (OriginStateDirectory.vertexKey C (MaskProgram.erased p)) (vertexKey_erasure C p) xs).symm

theorem directory_lookup_spec (c : PositionDirectory.Prices) (letter : Fin n → P → Bool)
    (xs : List (Vertex C p))
    (hx : xs.map (erase C p) =
      OriginCanonical.vertices C (MaskProgram.erased p) (ConcreteModel.referenceListing C) letter) :
    ∀ q s, ∃ i,
      PositionDirectory.read
        (PositionDirectory.prepareTimed c (n * (2 * p.store.next)) (vertexKey C p) xs).1
        (slot p q s) = some i ∧ i < xs.length ∧ xs[i]? = some (.atOrigin q s .state) := by
  intro q s
  obtain ⟨i, hi, hl, hv⟩ := OriginStateDirectory.directory_lookup_spec C (MaskProgram.erased p)
    c (ConcreteModel.referenceListing C) letter (xs.map (erase C p)) hx q s
  erw [← directory_erasure C p c xs] at hi
  refine ⟨i, hi, by simpa only [List.length_map] using hl, ?_⟩
  cases he : xs[i]? with
  | none => simp [List.getElem?_map, he] at hv
  | some v =>
      have hv' : erase C p v = .state q s := by simpa [List.getElem?_map, he] using hv
      rw [erase_state_eq C p v q s hv']

structure Bundle (letter : Fin n → P → Bool) where
  vertices : List (Vertex C p)
  directory : PositionDirectory.Directory (n * (2 * p.store.next))
  vertices_ok : vertices.map (erase C p) =
    OriginCanonical.vertices C (MaskProgram.erased p) (ConcreteModel.referenceListing C) letter
  lookup_ok : ∀ q s, ∃ i, PositionDirectory.read directory (slot p q s) = some i ∧
    i < vertices.length ∧ vertices[i]? = some (.atOrigin q s .state)

def stateOffset {letter : Fin n → P → Bool} (b : Bundle C p letter)
    (q : ProgramState p) (s : Fin n) : Nat :=
  (PositionDirectory.read b.directory (slot p q s)).get (by
    obtain ⟨i, hi, _⟩ := b.lookup_ok q s
    simp [hi])

theorem stateOffset_spec {letter : Fin n → P → Bool} (b : Bundle C p letter)
    (q : ProgramState p) (s : Fin n) :
    stateOffset C p b q s < b.vertices.length ∧
      b.vertices[stateOffset C p b q s]? = some (.atOrigin q s .state) := by
  obtain ⟨i, hi, hl, hv⟩ := b.lookup_ok q s
  have he : stateOffset C p b q s = i := by simp [stateOffset, hi]
  rw [he]
  exact ⟨hl, hv⟩

/-- One arithmetic key and one array read; length appears only in the type. -/
def queryTimed (d : PositionDirectory.Prices) {letter : Fin n → P → Bool}
    (b : Bundle C p letter) (q : ProgramState p) (s : Fin n) : Fin b.vertices.length × Nat :=
  (⟨stateOffset C p b q s, (stateOffset_spec C p b q s).1⟩, d.key + d.read + 8)

theorem queryTimed_value (d : PositionDirectory.Prices) {letter : Fin n → P → Bool}
    (b : Bundle C p letter) (q : ProgramState p) (s : Fin n) :
    b.vertices[(queryTimed C p d b q s).1.val]? = some (.atOrigin q s .state) :=
  (stateOffset_spec C p b q s).2

theorem queryTimed_cost (d : PositionDirectory.Prices) {letter : Fin n → P → Bool}
    (b : Bundle C p letter) (q : ProgramState p) (s : Fin n) :
    (queryTimed C p d b q s).2 = d.key + d.read + 8 := rfl

def kind : Vertex C p → Kind
  | .atOrigin _ _ .state => .root
  | .atOrigin _ _ (.support _) => .branch
  | .atOrigin _ _ (.atom _ _) => .atom
  | .atOrigin _ _ (.choice _ _) => .choice
  | .top | .bot => .sink

theorem kind_erasure (v : Vertex C p) :
    OriginParentOffsets.kind C (MaskProgram.erased p) (erase C p v) = kind C p v := by
  cases v with
  | top => rfl
  | bot => rfl
  | atOrigin q s v =>
      cases v with
      | state => rfl
      | support H => rfl
      | atom H x => rfl
      | choice H v => cases v <;> rfl

theorem parents_erasure (tagPrice : Nat) (xs : List (Vertex C p)) :
    (scanTimed tagPrice (kind C p) empty 0 xs).1.map (mapEntry (erase C p)) =
      (scanTimed tagPrice (OriginParentOffsets.kind C (MaskProgram.erased p)) empty 0
        (xs.map (erase C p))).1 :=
  parent_scan_map tagPrice (erase C p) (kind C p)
    (OriginParentOffsets.kind C (MaskProgram.erased p)) (kind_erasure C p) empty 0 xs

theorem parents_sound (tagPrice : Nat) (xs : List (Vertex C p)) :
    ∀ e ∈ (scanTimed tagPrice (kind C p) empty 0 xs).1,
      xs[e.address]? = some e.value ∧
        ∀ i v, e.parentRef = some (i, v) → i < e.address ∧ xs[i]? = some v :=
  scanTimed_sound tagPrice (kind C p) xs empty 0 xs (sound_empty xs 0)
    (fun i hi => by simp [hi])

theorem parents_semantic_spec (tagPrice : Nat) (letter : Fin n → P → Bool)
    (xs : List (Vertex C p))
    (hx : xs.map (erase C p) =
      OriginCanonical.vertices C (MaskProgram.erased p) (ConcreteModel.referenceListing C) letter) :
    ∀ e ∈ (scanTimed tagPrice (kind C p) empty 0 xs).1,
      e.parentRef.map (fun r => erase C p r.2) =
        OriginParentOffsets.parentVertex C (MaskProgram.erased p) (erase C p e.value) ∧
      ∀ i v, e.parentRef = some (i, v) →
        OriginArena.Edge C (MaskProgram.erased p) letter (erase C p v) (erase C p e.value) := by
  intro e he
  have hm : mapEntry (erase C p) e ∈
      (scanTimed tagPrice (OriginParentOffsets.kind C (MaskProgram.erased p)) empty 0
        (OriginCanonical.vertices C (MaskProgram.erased p) (ConcreteModel.referenceListing C) letter)).1 := by
    rw [← hx, ← parents_erasure C p tagPrice xs]
    exact List.mem_map.mpr ⟨e, he, rfl⟩
  have hp := OriginParentOffsets.scan_parent_spec C (MaskProgram.erased p) tagPrice
    (ConcreteModel.referenceListing C) letter _ hm
  refine ⟨?_, ?_⟩
  · simpa only [mapEntry, Option.map_map, mapRef, Function.comp_def] using hp.2.1
  · intro i v hv
    exact (hp.2.2 i (erase C p v) (by simp [mapEntry, hv, mapRef])).2.2

variable {raw : TransitionDirectory.Raw (Fin n) a n}
variable (h : TransitionDirectoryCGS.Represents C raw) (model : ConcreteModel.Table raw)

def stateTimed (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
    (equal : Nat) (d : PositionDirectory.Prices) (read : Fin n → P → Bool × Nat) :
    Bundle C p (fun s x => (read s x).1) × Nat :=
  let vs := ConcreteVertices.verticesTimed C p h model c keyPrices equal read
  let ds := PositionDirectory.prepareTimed d (n * (2 * p.store.next)) (vertexKey C p) vs.1
  (⟨vs.1, ds.1, ConcreteVertices.verticesTimed_erasure C p h model c keyPrices equal read,
    directory_lookup_spec C p d _ vs.1
      (ConcreteVertices.verticesTimed_erasure C p h model c keyPrices equal read)⟩,
    vs.2 + ds.2 + 2)

theorem stateTimed_vertices (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
    (equal : Nat) (d : PositionDirectory.Prices) (read : Fin n → P → Bool × Nat) :
    (stateTimed C p h model c keyPrices equal d read).1.vertices =
      (ConcreteVertices.verticesTimed C p h model c keyPrices equal read).1 := rfl

theorem stateTimed_directory_size (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
    (equal : Nat) (d : PositionDirectory.Prices) (read : Fin n → P → Bool × Nat) :
    (stateTimed C p h model c keyPrices equal d read).1.directory.data.size = n * (2 * p.store.next) :=
  (stateTimed C p h model c keyPrices equal d read).1.directory.size_ok

def prepareTimed (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
    (equal : Nat) (d : PositionDirectory.Prices) (tagPrice : Nat) (read : Fin n → P → Bool × Nat) :
    (Bundle C p (fun s x => (read s x).1) × List (Entry (Vertex C p))) × Nat :=
  let b := stateTimed C p h model c keyPrices equal d read
  let ps := scanTimed tagPrice (kind C p) empty 0 b.1.vertices
  ((b.1, ps.1), b.2 + ps.2 + 2)

theorem prepareTimed_vertices (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
    (equal : Nat) (d : PositionDirectory.Prices) (tagPrice : Nat) (read : Fin n → P → Bool × Nat) :
    (prepareTimed C p h model c keyPrices equal d tagPrice read).1.1.vertices.map (erase C p) =
      OriginCanonical.vertices C (MaskProgram.erased p) (ConcreteModel.referenceListing C)
        (fun s x => (read s x).1) :=
  (prepareTimed C p h model c keyPrices equal d tagPrice read).1.1.vertices_ok

theorem prepareTimed_erase (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
    (equal : Nat) (d : PositionDirectory.Prices) (tagPrice : Nat) (read : Fin n → P → Bool × Nat) :
    (prepareTimed C p h model c keyPrices equal d tagPrice read).1.2.map Entry.value =
      (prepareTimed C p h model c keyPrices equal d tagPrice read).1.1.vertices :=
  scanTimed_erase tagPrice (kind C p) empty 0 _

theorem prepareTimed_entries_erasure (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
    (equal : Nat) (d : PositionDirectory.Prices) (tagPrice : Nat) (read : Fin n → P → Bool × Nat) :
    (prepareTimed C p h model c keyPrices equal d tagPrice read).1.2.map (mapEntry (erase C p)) =
      (scanTimed tagPrice (OriginParentOffsets.kind C (MaskProgram.erased p)) empty 0
        (OriginCanonical.vertices C (MaskProgram.erased p) (ConcreteModel.referenceListing C)
          (fun s x => (read s x).1))).1 := by
  simp only [prepareTimed, parents_erasure, stateTimed_vertices, ConcreteVertices.verticesTimed_erasure]

theorem prepareTimed_parent_spec (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
    (equal : Nat) (d : PositionDirectory.Prices) (tagPrice : Nat) (read : Fin n → P → Bool × Nat) :
    ∀ e ∈ (prepareTimed C p h model c keyPrices equal d tagPrice read).1.2,
      (prepareTimed C p h model c keyPrices equal d tagPrice read).1.1.vertices[e.address]? = some e.value ∧
      e.parentRef.map (fun r => erase C p r.2) =
        OriginParentOffsets.parentVertex C (MaskProgram.erased p) (erase C p e.value) ∧
      ∀ i v, e.parentRef = some (i, v) → i < e.address ∧
        (prepareTimed C p h model c keyPrices equal d tagPrice read).1.1.vertices[i]? = some v ∧
        OriginArena.Edge C (MaskProgram.erased p) (fun s x => (read s x).1)
          (erase C p v) (erase C p e.value) := by
  intro e he
  have hs := parents_sound C p tagPrice
    (stateTimed C p h model c keyPrices equal d read).1.vertices e he
  have hp := parents_semantic_spec C p tagPrice (fun s x => (read s x).1)
    (stateTimed C p h model c keyPrices equal d read).1.vertices
    (stateTimed C p h model c keyPrices equal d read).1.vertices_ok e he
  exact ⟨hs.1, hp.1, fun i v hv => ⟨(hs.2 i v hv).1, (hs.2 i v hv).2, hp.2 i v hv⟩⟩

theorem prepareTimed_covers (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
    (equal : Nat) (d : PositionDirectory.Prices) (tagPrice : Nat) (read : Fin n → P → Bool × Nat)
    (w : OriginArena.Vertex C (MaskProgram.erased p))
    (hw : OriginArena.Valid C (MaskProgram.erased p) (fun s x => (read s x).1) w) :
    ∃ e ∈ (prepareTimed C p h model c keyPrices equal d tagPrice read).1.2, erase C p e.value = w := by
  have hm := (OriginCanonical.mem_vertices_iff_valid C (MaskProgram.erased p)
    (ConcreteModel.referenceListing C) (fun s x => (read s x).1) w).mpr hw
  rw [← prepareTimed_vertices C p h model c keyPrices equal d tagPrice read,
    ← prepareTimed_erase C p h model c keyPrices equal d tagPrice read, List.map_map] at hm
  exact List.mem_map.mp hm

def blockBudget (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
    (equal a k : Nat) (d : PositionDirectory.Prices) (tagPrice : Nat) : Nat :=
  ConcreteVertices.blockBudget c keyPrices equal a k + 211 + d.initCell +
    23 * (PositionDirectory.scanUnit d + ParentOffsets.scanUnit tagPrice)

theorem prepareTimed_length (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
    (equal : Nat) (d : PositionDirectory.Prices) (tagPrice : Nat) (read : Fin n → P → Bool × Nat) :
    (prepareTimed C p h model c keyPrices equal d tagPrice read).1.2.length ≤
      46 * p.store.next * volume C + 2 := by
  simp only [prepareTimed, scanTimed_length, stateTimed_vertices]
  exact ConcreteVertices.verticesTimed_length C p h model c keyPrices equal read

theorem prepareTimed_bound (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
    (equal : Nat) (d : PositionDirectory.Prices) (tagPrice : Nat) (read : Fin n → P → Bool × Nat)
    (k : Nat) (hk : ∀ s x, (read s x).2 ≤ k) :
    (prepareTimed C p h model c keyPrices equal d tagPrice read).2 ≤
      21 + 2 * (PositionDirectory.scanUnit d + ParentOffsets.scanUnit tagPrice) +
        (c.reserveCell + c.push + 19) * p.store.next +
        (10 + blockBudget c keyPrices equal a k d tagPrice * (2 * p.store.next)) * volume C := by
  have hc := ConcreteVertices.verticesTimed_bound C p h model c keyPrices equal read k hk
  have hl := ConcreteVertices.verticesTimed_length C p h model c keyPrices equal read
  have hm := Nat.mul_le_mul_left
    (PositionDirectory.scanUnit d + ParentOffsets.scanUnit tagPrice) hl
  have ha := Nat.mul_le_mul_left d.initCell
    (Nat.mul_le_mul_right (2 * p.store.next) (states_le_volume C))
  simp only [prepareTimed, stateTimed, PositionDirectory.prepareTimed_cost, scanTimed_cost, blockBudget]
  nlinarith

theorem compiled_prepareTimed_bound (f : Input P (Mask a))
    (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
    (equal : Nat) (d : PositionDirectory.Prices) (tagPrice : Nat) (read : Fin n → P → Bool × Nat)
    (k : Nat) (hk : ∀ s x, (read s x).2 ≤ k) :
    (prepareTimed C (compileInput f) h model c keyPrices equal d tagPrice read).2 ≤
      21 + 2 * (PositionDirectory.scanUnit d + ParentOffsets.scanUnit tagPrice) +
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
  have hp := Nat.mul_le_mul_left
    ((c.reserveCell + c.push + 19) * (2 * inputNodeCount f)) hT
  have ht := Nat.mul_le_mul_right (volume C) (Nat.mul_le_mul_left 10 hN)
  simp only [Nat.mul_one] at hp ht
  nlinarith

end Path2.ConcreteDirectories
