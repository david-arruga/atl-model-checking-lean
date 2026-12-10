import Path2.ParentOffsets

/-!
Actual structural parent offsets for the canonical origin list. A three-slot
preorder scan records state->support, support->atom and atom->choice endpoints.
The preparation composes the existing state-directory constructor with this
scan, retaining both results. Transition responses, sinks and indexed adjacency
rows are separate; this layer certifies every auxiliary vertex's parent link.
-/
namespace Path2.OriginParentOffsets

open ATLExecutable ACGFiniteEnumeration ACGFiniteMoveVolume OriginArena ParentOffsets

variable {P Agt S : Type}
variable (C : CGS P Agt S) (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

def kind : Vertex C p → Kind
  | .state _ _ => .root
  | .support _ _ _ => .branch
  | .atom _ _ _ _ => .atom
  | .boxChoice _ _ _ _ _ _ | .diaChoice _ _ _ _ _ _ => .choice
  | .top | .bot => .sink

def parentVertex : Vertex C p → Option (Vertex C p)
  | .support q s _ => some (.state q s)
  | .atom q s H _ => some (.support q s H)
  | .boxChoice q s H target A _ => some (.atom q s H (.box target A))
  | .diaChoice q s H target A _ => some (.atom q s H (.diamond target A))
  | .state _ _ | .top | .bot => none

theorem choices_follow (E : Listing C) (q : ProgramState p) (s : S)
    (H : Finset (OriginArena.ExecAtom p)) (a : OriginArena.ExecAtom p)
    (ctx : Context (Vertex C p)) (ha : ctx.atom = some (.atom q s H a)) :
    Follows (kind C p) (parentVertex C p) ctx (OriginEnumeration.choiceVertices C p E q s H a) ∧
      finish (kind C p) ctx (OriginEnumeration.choiceVertices C p E q s H a) = ctx := by
  cases a with
  | silent target => exact ⟨trivial, rfl⟩
  | box target A =>
      change Follows _ _ ctx ((E.moves A s).map _) ∧ finish _ ctx ((E.moves A s).map _) = ctx
      induction E.moves A s with
      | nil => exact ⟨trivial, rfl⟩
      | cons mu ms ih =>
          exact ⟨⟨ha, ih.1⟩, ih.2⟩
  | diamond target A =>
      change Follows _ _ ctx ((E.moves (flipCoal A) s).map _) ∧
        finish _ ctx ((E.moves (flipCoal A) s).map _) = ctx
      induction E.moves (flipCoal A) s with
      | nil => exact ⟨trivial, rfl⟩
      | cons nu ms ih =>
          exact ⟨⟨ha, ih.1⟩, ih.2⟩

theorem atomBlock_follows (E : Listing C) (q : ProgramState p) (s : S)
    (H : Finset (OriginArena.ExecAtom p)) (a : OriginArena.ExecAtom p)
    (ctx : Context (Vertex C p)) (hh : ctx.branch = some (.support q s H)) :
    Follows (kind C p) (parentVertex C p) ctx (OriginEnumeration.atomBlock C p E q s H a) ∧
      (finish (kind C p) ctx (OriginEnumeration.atomBlock C p E q s H a)).root = ctx.root ∧
      (finish (kind C p) ctx (OriginEnumeration.atomBlock C p E q s H a)).branch = ctx.branch := by
  have h := choices_follow C p E q s H a (enter ctx .atom (.atom q s H a)) rfl
  refine ⟨⟨hh, h.1⟩, ?_, ?_⟩
  · change (finish _ (enter ctx .atom (.atom q s H a)) _).root = ctx.root
    rw [h.2]; rfl
  · change (finish _ (enter ctx .atom (.atom q s H a)) _).branch = ctx.branch
    rw [h.2]; rfl

theorem supportBlock_follows (E : Listing C) (q : ProgramState p) (s : S)
    (H : Finset (OriginArena.ExecAtom p)) (ctx : Context (Vertex C p))
    (hs : ctx.root = some (.state q s)) :
    Follows (kind C p) (parentVertex C p) ctx (OriginCanonical.supportBlock C p E q s H) ∧
      (finish (kind C p) ctx (OriginCanonical.supportBlock C p E q s H)).root = ctx.root := by
  let I : Context (Vertex C p) → Prop := fun c =>
    c.root = ctx.root ∧ c.branch = some (.support q s H)
  have h := follows_flatMap (kind C p) (parentVertex C p) I
    (OriginEnumeration.atomBlock C p E q s H) (OriginCanonical.atoms p q H)
    (fun a _ c hc => by
      have ha := atomBlock_follows C p E q s H a c hc.2
      exact ⟨ha.1, ha.2.1.trans hc.1, ha.2.2.trans hc.2⟩)
    (enter ctx .branch (.support q s H)) ⟨rfl, rfl⟩
  exact ⟨⟨hs, h.1⟩, h.2.1⟩

theorem stateBlock_follows (E : Listing C) (letter : S → P → Bool)
    (q : ProgramState p) (s : S) (ctx : Context (Vertex C p)) :
    Follows (kind C p) (parentVertex C p) ctx (OriginCanonical.stateBlock C p E letter q s) := by
  have h := follows_flatMap (kind C p) (parentVertex C p)
    (fun c => c.root = some (.state q s)) (OriginCanonical.supportBlock C p E q s)
    (OriginCanonical.supports p q (letter s))
    (fun H _ c hc => by
      have hH := supportBlock_follows C p E q s H c hc
      exact ⟨hH.1, hH.2.trans hc⟩)
    (enter ctx .root (.state q s)) rfl
  exact ⟨rfl, h.1⟩

theorem vertices_follow (E : Listing C) (letter : S → P → Bool)
    (ctx : Context (Vertex C p)) :
    Follows (kind C p) (parentVertex C p) ctx (OriginCanonical.vertices C p E letter) := by
  have hf := follows_flatMap (kind C p) (parentVertex C p) (fun _ => True)
    (fun s => (programStateList p).flatMap (fun q => OriginCanonical.stateBlock C p E letter q s))
    E.states (fun s _ c _ => by
      exact follows_flatMap (kind C p) (parentVertex C p) (fun _ => True)
        (fun q => OriginCanonical.stateBlock C p E letter q s) (programStateList p)
        (fun q _ d _ => ⟨stateBlock_follows C p E letter q s d, trivial⟩) c trivial)
    ctx trivial
  apply (follows_append (kind C p) (parentVertex C p) ctx _ [.top, .bot]).mpr
  exact ⟨hf.1, by simp [Follows, kind, parentVertex, parent, enter, empty]⟩

theorem parentVertex_edge (letter : S → P → Bool) (v w : Vertex C p)
    (hw : Valid C p letter w) (h : parentVertex C p w = some v) : Edge C p letter v w := by
  cases w with
  | state q s => cases h
  | support q s H =>
      cases h
      exact .state_support q s H hw
  | atom q s H a =>
      cases h
      exact .support_atom q s H a hw.1 hw.2
  | boxChoice q s H target A mu =>
      cases h
      exact .atom_box_choice q s H target A hw.1 hw.2 mu
  | diaChoice q s H target A nu =>
      cases h
      exact .atom_dia_choice q s H target A hw.1 hw.2 nu
  | top => cases h
  | bot => cases h

theorem scan_parent_spec (tagPrice : Nat) (E : Listing C) (letter : S → P → Bool) :
    ∀ e ∈ (scanTimed tagPrice (kind C p) empty 0 (OriginCanonical.vertices C p E letter)).1,
      (OriginCanonical.vertices C p E letter)[e.address]? = some e.value ∧
      e.parentRef.map Prod.snd = parentVertex C p e.value ∧
      ∀ i v, e.parentRef = some (i, v) →
        i < e.address ∧ (OriginCanonical.vertices C p E letter)[i]? = some v ∧
          Edge C p letter v e.value := by
  intro e he
  have hp := scanTimed_parents tagPrice (kind C p) (parentVertex C p) empty 0
    (OriginCanonical.vertices C p E letter) (vertices_follow C p E letter _) e he
  have hs := scanTimed_sound tagPrice (kind C p) (OriginCanonical.vertices C p E letter)
    empty 0 (OriginCanonical.vertices C p E letter) (sound_empty _ _)
    (fun i hi => by simp [hi]) e he
  refine ⟨hs.1, hp, ?_⟩
  intro i v hv
  have hr := hs.2 i v hv
  have hm : e.value ∈ OriginCanonical.vertices C p E letter := by
    rw [← scanTimed_erase tagPrice (kind C p) empty 0 (OriginCanonical.vertices C p E letter)]
    exact List.mem_map.mpr ⟨e, he, rfl⟩
  have hpar : parentVertex C p e.value = some v := by simpa [hv] using hp.symm
  exact ⟨hr.1, hr.2, parentVertex_edge C p letter v e.value
    ((OriginCanonical.mem_vertices_iff_valid C p E letter _).mp hm) hpar⟩

end Path2.OriginParentOffsets

namespace Path2.OriginParentOffsets

open ATLExecutable ACGFiniteEnumeration ACGFiniteMoveVolume OriginArena ParentOffsets

variable {P Agt : Type} {n : Nat}
variable (C : CGS P Agt (Fin n)) (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt]

def prepareTimed (c : OriginStateDirectory.Prices) (tagPrice : Nat) (E : Listing C)
    (letter : Fin n → P → Bool) :
    (OriginStateDirectory.Bundle C p E letter × List (Entry (Vertex C p))) × Nat :=
  let b := OriginStateDirectory.prepareTimed C p c E letter
  let r := scanTimed tagPrice (kind C p) empty 0 b.1.vertices
  ((b.1, r.1), b.2 + r.2 + 2)

theorem prepareTimed_vertices (c : OriginStateDirectory.Prices) (tagPrice : Nat)
    (E : Listing C) (letter : Fin n → P → Bool) :
    (prepareTimed C p c tagPrice E letter).1.1.vertices = OriginCanonical.vertices C p E letter :=
  OriginStateDirectory.prepareTimed_vertices C p c E letter

theorem prepareTimed_entries (c : OriginStateDirectory.Prices) (tagPrice : Nat)
    (E : Listing C) (letter : Fin n → P → Bool) :
    (prepareTimed C p c tagPrice E letter).1.2 =
      (scanTimed tagPrice (kind C p) empty 0 (OriginCanonical.vertices C p E letter)).1 := by
  simp only [prepareTimed, OriginStateDirectory.prepareTimed_vertices]

theorem prepareTimed_erase (c : OriginStateDirectory.Prices) (tagPrice : Nat)
    (E : Listing C) (letter : Fin n → P → Bool) :
    (prepareTimed C p c tagPrice E letter).1.2.map Entry.value =
      (prepareTimed C p c tagPrice E letter).1.1.vertices := by
  exact scanTimed_erase tagPrice (kind C p) empty 0 _

theorem prepareTimed_parent_spec (c : OriginStateDirectory.Prices) (tagPrice : Nat)
    (E : Listing C) (letter : Fin n → P → Bool) :
    ∀ e ∈ (prepareTimed C p c tagPrice E letter).1.2,
      (OriginCanonical.vertices C p E letter)[e.address]? = some e.value ∧
      e.parentRef.map Prod.snd = parentVertex C p e.value ∧
      ∀ i v, e.parentRef = some (i, v) →
        i < e.address ∧ (OriginCanonical.vertices C p E letter)[i]? = some v ∧
          Edge C p letter v e.value := by
  rw [prepareTimed_entries]
  exact scan_parent_spec C p tagPrice E letter

theorem prepareTimed_covers (c : OriginStateDirectory.Prices) (tagPrice : Nat)
    (E : Listing C) (letter : Fin n → P → Bool) (w : Vertex C p)
    (hw : Valid C p letter w) :
    ∃ e ∈ (prepareTimed C p c tagPrice E letter).1.2, e.value = w := by
  have hm := (OriginCanonical.mem_vertices_iff_valid C p E letter w).mpr hw
  rw [← prepareTimed_vertices C p c tagPrice E letter,
    ← prepareTimed_erase C p c tagPrice E letter] at hm
  exact List.mem_map.mp hm

theorem prepareTimed_auxiliary_complete (c : OriginStateDirectory.Prices) (tagPrice : Nat)
    (E : Listing C) (letter : Fin n → P → Bool) (v w : Vertex C p)
    (hw : Valid C p letter w) (hp : parentVertex C p w = some v) :
    ∃ e ∈ (prepareTimed C p c tagPrice E letter).1.2, ∃ i,
      e.value = w ∧ e.parentRef = some (i, v) ∧ i < e.address ∧
      (OriginCanonical.vertices C p E letter)[i]? = some v ∧
      (OriginCanonical.vertices C p E letter)[e.address]? = some w ∧ Edge C p letter v w := by
  obtain ⟨e, he, hwv⟩ := prepareTimed_covers C p c tagPrice E letter w hw
  have hs := prepareTimed_parent_spec C p c tagPrice E letter e he
  have hm : e.parentRef.map Prod.snd = some v := by rw [hs.2.1, hwv, hp]
  cases hpar : e.parentRef with
  | none => simp [hpar] at hm
  | some pair =>
      obtain ⟨i, u⟩ := pair
      have hu : u = v := by simpa [hpar] using hm
      subst u
      have hr := hs.2.2 i v hpar
      exact ⟨e, he, i, hwv, hpar, hr.1, hr.2.1, hwv ▸ hs.1, hwv ▸ hr.2.2⟩

def blockBudget (c : OriginStateDirectory.Prices) (tagPrice : Nat) : Nat :=
  OriginStateDirectory.blockBudget c + 23 * scanUnit tagPrice

theorem prepareTimed_bound (c : OriginStateDirectory.Prices) (tagPrice : Nat)
    (E : Listing C) (letter : Fin n → P → Bool) :
    (prepareTimed C p c tagPrice E letter).2 ≤
      20 + 2 * PositionDirectory.scanUnit c.directory + 2 * scanUnit tagPrice +
        (c.vertices.base.arrays.reserveCell + c.vertices.base.arrays.push + 19) * p.store.next +
        (5 + blockBudget c tagPrice * (programStateList p).length) * moveVolume C E := by
  have hc := OriginStateDirectory.prepareTimed_bound C p c E letter
  have hl := CanonicalConstruction.verticesTimed_length C p c.vertices E letter
  rw [CanonicalConstruction.verticesTimed_value] at hl
  have hm := Nat.mul_le_mul_left (scanUnit tagPrice) hl
  simp only [prepareTimed, scanTimed_cost, OriginStateDirectory.prepareTimed_vertices, blockBudget]
  nlinarith

theorem compiled_prepareTimed_linear (c : OriginStateDirectory.Prices) (tagPrice : Nat)
    (f : Input P (CoalitionCode Agt)) (E : Listing C) (letter : Fin n → P → Bool) :
    (prepareTimed C (compileInput f) c tagPrice E letter).2 ≤
      20 + 2 * PositionDirectory.scanUnit c.directory + 2 * scanUnit tagPrice +
        (2 * (c.vertices.base.arrays.reserveCell + c.vertices.base.arrays.push + 19) + 5 +
          4 * blockBudget c tagPrice) * inputNodeCount f * moveVolume C E := by
  have h := prepareTimed_bound C (compileInput f) c tagPrice E letter
  rw [ACGFiniteEnumerationSize.programStateList_length] at h
  have hq := compileInput_linear_states f
  have hr : (compileInput f).store.next ≤ 2 * inputNodeCount f := by omega
  have hmr := Nat.mul_le_mul_left (c.vertices.base.arrays.reserveCell + c.vertices.base.arrays.push + 19) hr
  have hmq := Nat.mul_le_mul_right (moveVolume C E)
    (Nat.add_le_add_left (Nat.mul_le_mul_left (blockBudget c tagPrice) hq) 5)
  have hN := inputNodeCount_pos f
  have hT := OriginOccurrenceIndex.one_le_moveVolume C E
  have hp := Nat.mul_le_mul_left
    ((c.vertices.base.arrays.reserveCell + c.vertices.base.arrays.push + 19) * (2 * inputNodeCount f)) hT
  have ht := Nat.mul_le_mul_right (moveVolume C E) (Nat.mul_le_mul_left 5 hN)
  simp only [Nat.mul_one] at hp ht
  nlinarith

end Path2.OriginParentOffsets
