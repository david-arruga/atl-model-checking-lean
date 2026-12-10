import Path2.LocalUnique

/-!
Canonical origin vertices obtained by deduplicating only local support and
atom lists. No global vertex equality or search is used. Move and CGS-state
lists already have the supplied Listing's no-duplicate guarantees.

The semantic vertex type and edge relation do not change. The generated list
is duplicate-free and covers exactly the old valid arena. The old ordered
enumeration is preserved as a separate reference, not redefined here.
-/
namespace Path2.OriginCanonical

open ATLExecutable ACGExecutableTransition ACGFiniteEnumeration
open OriginArena LocalUnique

variable {P Agt S : Type}
variable (C : CGS P Agt S) (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

def supports (q : ProgramState p) (letter : P → Bool) :=
  unique (programSupportList p q letter)

def atoms (q : ProgramState p) (H : Finset (OriginArena.ExecAtom p)) :=
  unique (OriginEnumeration.supportAtoms p q H)

def supportBlock (E : Listing C) (q : ProgramState p) (s : S)
    (H : Finset (OriginArena.ExecAtom p)) : List (Vertex C p) :=
  .support q s H :: (atoms p q H).flatMap (OriginEnumeration.atomBlock C p E q s H)

def stateBlock (E : Listing C) (letter : S → P → Bool)
    (q : ProgramState p) (s : S) : List (Vertex C p) :=
  .state q s :: (supports p q (letter s)).flatMap (supportBlock C p E q s)

def vertices (E : Listing C) (letter : S → P → Bool) : List (Vertex C p) :=
  E.states.flatMap (fun s => (programStateList p).flatMap
    (fun q => stateBlock C p E letter q s)) ++ [.top, .bot]

theorem supports_length_le (q : ProgramState p) (letter : P → Bool) :
    (supports p q letter).length ≤ 2 :=
  (unique_length_le _).trans
    (ACGFiniteEnumerationSize.programSupportList_length_le_two p q letter)

theorem atoms_length_le (q : ProgramState p) (H : Finset (OriginArena.ExecAtom p)) :
    (atoms p q H).length ≤ 5 :=
  (unique_length_le _).trans (OriginSize.supportAtoms_length_le p q H)

theorem mem_supportBlock (E : Listing C) (q : ProgramState p) (s : S)
    (H : Finset (OriginArena.ExecAtom p)) (v : Vertex C p) :
    v ∈ supportBlock C p E q s H ↔
      v ∈ OriginEnumeration.supportBlock C p E q s H := by
  simp [supportBlock, OriginEnumeration.supportBlock, atoms]

theorem mem_stateBlock (E : Listing C) (letter : S → P → Bool)
    (q : ProgramState p) (s : S) (v : Vertex C p) :
    v ∈ stateBlock C p E letter q s ↔
      v ∈ OriginEnumeration.stateBlock C p E letter q s := by
  simp only [stateBlock, OriginEnumeration.stateBlock, List.mem_cons, List.mem_flatMap,
    supports, mem_unique, mem_supportBlock]

theorem mem_vertices (E : Listing C) (letter : S → P → Bool) (v : Vertex C p) :
    v ∈ vertices C p E letter ↔ v ∈ OriginEnumeration.vertices C p E letter := by
  simp only [vertices, OriginEnumeration.vertices, List.mem_append, List.mem_flatMap,
    mem_stateBlock]

theorem mem_vertices_iff_valid (E : Listing C) (letter : S → P → Bool) (v : Vertex C p) :
    v ∈ vertices C p E letter ↔ Valid C p letter v :=
  (mem_vertices C p E letter v).trans (OriginEnumeration.mem_vertices_iff_valid C p E letter v)

def sourceTag : Vertex C p → Option (ProgramState p × S)
  | .state q s | .support q s _ | .atom q s _ _ |
      .boxChoice q s _ _ _ _ | .diaChoice q s _ _ _ _ => some (q, s)
  | .top | .bot => none

def supportTag : Vertex C p → Option (Finset (OriginArena.ExecAtom p))
  | .support _ _ H | .atom _ _ H _ | .boxChoice _ _ H _ _ _ |
      .diaChoice _ _ H _ _ _ => some H
  | _ => none

def atomTag : Vertex C p → Option (OriginArena.ExecAtom p)
  | .atom _ _ _ a => some a
  | .boxChoice _ _ _ target A _ => some (.box target A)
  | .diaChoice _ _ _ target A _ => some (.diamond target A)
  | _ => none

theorem choice_tags (E : Listing C) (q : ProgramState p) (s : S)
    (H : Finset (OriginArena.ExecAtom p)) (a : OriginArena.ExecAtom p) :
    ∀ v ∈ OriginEnumeration.choiceVertices C p E q s H a,
      sourceTag C p v = some (q, s) ∧ supportTag C p v = some H ∧ atomTag C p v = some a := by
  cases a <;> simp [OriginEnumeration.choiceVertices, sourceTag, supportTag, atomTag]

theorem atomBlock_tags (E : Listing C) (q : ProgramState p) (s : S)
    (H : Finset (OriginArena.ExecAtom p)) (a : OriginArena.ExecAtom p) :
    ∀ v ∈ OriginEnumeration.atomBlock C p E q s H a,
      sourceTag C p v = some (q, s) ∧ supportTag C p v = some H ∧ atomTag C p v = some a := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨rfl, rfl, rfl⟩
  · exact choice_tags C p E q s H a v hv

theorem supportBlock_tags (E : Listing C) (q : ProgramState p) (s : S)
    (H : Finset (OriginArena.ExecAtom p)) :
    ∀ v ∈ supportBlock C p E q s H,
      sourceTag C p v = some (q, s) ∧ supportTag C p v = some H := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨rfl, rfl⟩
  · obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hv
    have h := atomBlock_tags C p E q s H a v ha
    exact ⟨h.1, h.2.1⟩

theorem stateBlock_tag (E : Listing C) (letter : S → P → Bool)
    (q : ProgramState p) (s : S) :
    ∀ v ∈ stateBlock C p E letter q s, sourceTag C p v = some (q, s) := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · rfl
  · obtain ⟨H, _, hH⟩ := List.mem_flatMap.mp hv
    exact (supportBlock_tags C p E q s H v hH).1

theorem choiceVertices_nodup (E : Listing C) (q : ProgramState p) (s : S)
    (H : Finset (OriginArena.ExecAtom p)) (a : OriginArena.ExecAtom p) :
    (OriginEnumeration.choiceVertices C p E q s H a).Nodup := by
  cases a with
  | silent target => exact List.nodup_nil
  | box target A =>
      exact nodup_map_of_injective _ (by intro x y h; cases h; rfl) _ (E.moves_nodup A s)
  | diamond target A =>
      exact nodup_map_of_injective _ (by intro x y h; cases h; rfl) _ (E.moves_nodup (flipCoal A) s)

theorem atomBlock_nodup (E : Listing C) (q : ProgramState p) (s : S)
    (H : Finset (OriginArena.ExecAtom p)) (a : OriginArena.ExecAtom p) :
    (OriginEnumeration.atomBlock C p E q s H a).Nodup := by
  apply List.nodup_cons.mpr
  refine ⟨?_, choiceVertices_nodup C p E q s H a⟩
  cases a <;> simp [OriginEnumeration.choiceVertices]

theorem supportBlock_nodup (E : Listing C) (q : ProgramState p) (s : S)
    (H : Finset (OriginArena.ExecAtom p)) : (supportBlock C p E q s H).Nodup := by
  apply List.nodup_cons.mpr
  constructor
  · intro h
    obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp h
    have ht := (atomBlock_tags C p E q s H a _ ha).2.2
    cases ht
  · exact nodup_flatMap_of_tag _ _ (atomTag C p) (unique_nodup _)
      (fun a _ => atomBlock_nodup C p E q s H a)
      (fun a _ v hv => (atomBlock_tags C p E q s H a v hv).2.2)

theorem stateBlock_nodup (E : Listing C) (letter : S → P → Bool)
    (q : ProgramState p) (s : S) : (stateBlock C p E letter q s).Nodup := by
  apply List.nodup_cons.mpr
  constructor
  · intro h
    obtain ⟨H, _, hH⟩ := List.mem_flatMap.mp h
    have ht := (supportBlock_tags C p E q s H _ hH).2
    cases ht
  · exact nodup_flatMap_of_tag _ _ (supportTag C p) (unique_nodup _)
      (fun H _ => supportBlock_nodup C p E q s H)
      (fun H _ v hv => (supportBlock_tags C p E q s H v hv).2)

theorem programStateList_nodup : (programStateList p).Nodup := by
  apply nodup_flatMap_of_tag _ _ (fun q => some q.1)
  · exact List.nodup_finRange _
  · intro i _; simp
  · intro i _ q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> rfl

theorem stateFamily_nodup (E : Listing C) (letter : S → P → Bool) (s : S) :
    ((programStateList p).flatMap (fun q => stateBlock C p E letter q s)).Nodup := by
  exact nodup_flatMap_of_tag _ _ (fun v => (sourceTag C p v).map Prod.fst)
    (programStateList_nodup p) (fun q _ => stateBlock_nodup C p E letter q s)
    (fun q _ v hv => by rw [stateBlock_tag C p E letter q s v hv]; rfl)

theorem vertices_nodup (E : Listing C) (letter : S → P → Bool) :
    (vertices C p E letter).Nodup := by
  have hf : (E.states.flatMap (fun s => (programStateList p).flatMap
      (fun q => stateBlock C p E letter q s))).Nodup := by
    apply nodup_flatMap_of_tag _ _ (fun v => (sourceTag C p v).map Prod.snd)
      E.states_nodup (fun s _ => stateFamily_nodup C p E letter s)
    intro s _ v hv
    obtain ⟨q, _, hq⟩ := List.mem_flatMap.mp hv
    rw [stateBlock_tag C p E letter q s v hq]
    rfl
  apply List.nodup_append.mpr
  refine ⟨hf, by simp, ?_⟩
  intro v hv w hw heq
  obtain ⟨s, _, hs⟩ := List.mem_flatMap.mp hv
  obtain ⟨q, _, hq⟩ := List.mem_flatMap.mp hs
  have ht := stateBlock_tag C p E letter q s v hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> subst v <;> cases ht

/-- The canonical list uses the original semantic successors. Every target
has exactly one occurrence by vertices_nodup; this is not a runtime search. -/
theorem successors_closed (E : Listing C) (letter : S → P → Bool)
    {v w : Vertex C p} (hv : v ∈ vertices C p E letter)
    (hw : w ∈ OriginEnumeration.successorList C p E letter v) :
    w ∈ vertices C p E letter :=
  (mem_vertices C p E letter w).mpr
    (OriginEnumeration.successors_closed C p E letter
      ((mem_vertices C p E letter v).mp hv) hw)

def edges (E : Listing C) (letter : S → P → Bool) : List (Vertex C p × Vertex C p) :=
  (vertices C p E letter).flatMap fun v =>
    (OriginEnumeration.successorList C p E letter v).map fun w => (v, w)

theorem mem_edges_iff (E : Listing C) (letter : S → P → Bool) (v w : Vertex C p) :
    (v, w) ∈ edges C p E letter ↔ Edge C p letter v w := by
  have hm : (v, w) ∈ edges C p E letter ↔
      (v, w) ∈ OriginEnumeration.edges C p E letter := by
    simp only [edges, OriginEnumeration.edges, List.mem_flatMap, mem_vertices]
  exact hm.trans (OriginEnumeration.mem_edges_iff C p E letter v w)

end Path2.OriginCanonical
