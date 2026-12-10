import Path2.OriginGame
import ACGFiniteUsedAtoms

/-!
Native list enumeration of the actual valid origin arena. Only supports of
the source transition and atoms in those supports generate auxiliary vertices.
Move choices use the supplied complete CGS listing. Lists may contain repeated
entries; their lengths are output-volume bounds, not construction-time bounds.
No equality oracle or enumeration of the whole origin-vertex type is used.
-/
namespace Path2.OriginEnumeration

open ATLExecutable ACGExecutableTransition ACGFiniteMoves
open ACGFiniteEnumeration ACGFiniteUsedAtoms OriginArena

variable {P Agt S : Type}
variable (C : CGS P Agt S) (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

def supportAtoms (q : ProgramState p) (H : Finset (OriginArena.ExecAtom p)) :
    List (OriginArena.ExecAtom p) :=
  (schemaAtomList (resolveRef p) (programSchema flipCoal p q)).filter
    (fun a => decide (a ∈ H))

theorem mem_supportAtoms (q : ProgramState p) (letter : P → Bool)
    (H : Finset (OriginArena.ExecAtom p))
    (hH : H ∈ programSupports flipCoal p q letter) (a : OriginArena.ExecAtom p) :
    a ∈ supportAtoms p q H ↔ a ∈ H := by
  constructor
  · intro h
    simpa using (List.mem_filter.mp h).2
  · intro ha
    exact List.mem_filter.mpr
      ⟨support_atom_mem_schema (resolveRef p) letter
        (programSchema flipCoal p q) H hH a ha, by simpa using ha⟩

def choiceVertices (E : Listing C) (q : ProgramState p) (s : S)
    (H : Finset (OriginArena.ExecAtom p)) :
    OriginArena.ExecAtom p → List (Vertex C p)
  | .silent _ => []
  | .box target A =>
      (E.moves A s).map fun mu => .boxChoice q s H target A mu
  | .diamond target A =>
      (E.moves (flipCoal A) s).map fun nu => .diaChoice q s H target A nu

def atomBlock (E : Listing C) (q : ProgramState p) (s : S)
    (H : Finset (OriginArena.ExecAtom p)) (a : OriginArena.ExecAtom p) :
    List (Vertex C p) :=
  .atom q s H a :: choiceVertices C p E q s H a

def supportBlock (E : Listing C) (q : ProgramState p) (s : S)
    (H : Finset (OriginArena.ExecAtom p)) : List (Vertex C p) :=
  .support q s H :: (supportAtoms p q H).flatMap (atomBlock C p E q s H)

def stateBlock (E : Listing C) (letter : S → P → Bool)
    (q : ProgramState p) (s : S) : List (Vertex C p) :=
  .state q s :: (programSupportList p q (letter s)).flatMap (supportBlock C p E q s)

def vertices (E : Listing C) (letter : S → P → Bool) : List (Vertex C p) :=
  E.states.flatMap (fun s => (programStateList p).flatMap
    (fun q => stateBlock C p E letter q s)) ++ [.top, .bot]

theorem stateBlock_mem_vertices (E : Listing C) (letter : S → P → Bool)
    (q : ProgramState p) (s : S) {v : Vertex C p}
    (hv : v ∈ stateBlock C p E letter q s) : v ∈ vertices C p E letter := by
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨s, E.states_complete s, List.mem_flatMap.mpr ?_⟩
  exact ⟨q, mem_programStateList p q, hv⟩

theorem supportBlock_mem_vertices (E : Listing C) (letter : S → P → Bool)
    (q : ProgramState p) (s : S) (H : Finset (OriginArena.ExecAtom p))
    (hH : H ∈ programSupports flipCoal p q (letter s)) {v : Vertex C p}
    (hv : v ∈ supportBlock C p E q s H) : v ∈ vertices C p E letter := by
  apply stateBlock_mem_vertices C p E letter q s
  exact List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr
    ⟨H, (mem_programSupportList_iff p q (letter s) H).mpr hH, hv⟩))

theorem atomBlock_mem_vertices (E : Listing C) (letter : S → P → Bool)
    (q : ProgramState p) (s : S) (H : Finset (OriginArena.ExecAtom p))
    (hH : H ∈ programSupports flipCoal p q (letter s))
    (a : OriginArena.ExecAtom p) (ha : a ∈ H) {v : Vertex C p}
    (hv : v ∈ atomBlock C p E q s H a) : v ∈ vertices C p E letter := by
  apply supportBlock_mem_vertices C p E letter q s H hH
  exact List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr
    ⟨a, (mem_supportAtoms p q (letter s) H hH a).mpr ha, hv⟩))

theorem mem_vertices_of_valid (E : Listing C) (letter : S → P → Bool)
    (v : Vertex C p) (hv : Valid C p letter v) : v ∈ vertices C p E letter := by
  cases v with
  | state q s =>
      exact stateBlock_mem_vertices C p E letter q s (by simp [stateBlock])
  | support q s H =>
      exact supportBlock_mem_vertices C p E letter q s H hv (by simp [supportBlock])
  | atom q s H a =>
      exact atomBlock_mem_vertices C p E letter q s H hv.1 a hv.2 (by simp [atomBlock])
  | boxChoice q s H target A mu =>
      apply atomBlock_mem_vertices C p E letter q s H hv.1 (.box target A) hv.2
      simp [atomBlock, choiceVertices, E.moves_complete A s mu]
  | diaChoice q s H target A nu =>
      apply atomBlock_mem_vertices C p E letter q s H hv.1 (.diamond target A) hv.2
      simp [atomBlock, choiceVertices, E.moves_complete (flipCoal A) s nu]
  | top => simp [vertices]
  | bot => simp [vertices]

theorem choiceVertices_valid (E : Listing C) (letter : S → P → Bool)
    (q : ProgramState p) (s : S) (H : Finset (OriginArena.ExecAtom p))
    (hH : H ∈ programSupports flipCoal p q (letter s))
    (a : OriginArena.ExecAtom p) (ha : a ∈ H) {v : Vertex C p}
    (hv : v ∈ choiceVertices C p E q s H a) : Valid C p letter v := by
  cases a with
  | silent target => simp [choiceVertices] at hv
  | box target A =>
      obtain ⟨mu, _, rfl⟩ := List.mem_map.mp hv
      exact ⟨hH, ha⟩
  | diamond target A =>
      obtain ⟨nu, _, rfl⟩ := List.mem_map.mp hv
      exact ⟨hH, ha⟩

theorem valid_of_mem_vertices (E : Listing C) (letter : S → P → Bool)
    {v : Vertex C p} (hv : v ∈ vertices C p E letter) : Valid C p letter v := by
  rcases List.mem_append.mp hv with hv | hv
  · obtain ⟨s, _, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨q, _, hv⟩ := List.mem_flatMap.mp hv
    rcases List.mem_cons.mp hv with rfl | hv
    · trivial
    · obtain ⟨H, hH, hv⟩ := List.mem_flatMap.mp hv
      have hs := (mem_programSupportList_iff p q (letter s) H).mp hH
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hs
      · obtain ⟨a, ha, hv⟩ := List.mem_flatMap.mp hv
        have hat := (mem_supportAtoms p q (letter s) H hs a).mp ha
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨hs, hat⟩
        · exact choiceVertices_valid C p E letter q s H hs a hat hv
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> trivial

theorem mem_vertices_iff_valid (E : Listing C) (letter : S → P → Bool)
    (v : Vertex C p) : v ∈ vertices C p E letter ↔ Valid C p letter v :=
  ⟨valid_of_mem_vertices C p E letter, mem_vertices_of_valid C p E letter v⟩

theorem valid_vertices_finite (E : Listing C) (letter : S → P → Bool) :
    Finite (OriginGame.OVertex C p letter) := by
  classical
  let vs := (vertices C p E letter).toFinset
  let f : OriginGame.OVertex C p letter → {v : Vertex C p // v ∈ vs} :=
    fun v => ⟨v.val, List.mem_toFinset.mpr (mem_vertices_of_valid C p E letter v.val v.property)⟩
  apply Finite.of_injective f
  intro x y h
  apply Subtype.ext
  exact congrArg (fun z : {v : Vertex C p // v ∈ vs} => z.val) h

/-- Native rows. Repeated successor states arising from different joint moves
are allowed; membership, rather than multiplicity, defines the arena edge. -/
def successorList (E : Listing C) (letter : S → P → Bool) :
    Vertex C p → List (Vertex C p)
  | .state q s =>
      (programSupportList p q (letter s)).map (fun H => .support q s H) ++ [.bot]
  | .support q s H => (supportAtoms p q H).map (fun a => .atom q s H a) ++ [.top]
  | .atom _ s _ (.silent target) => [.state target s]
  | .atom q s H (.box target A) =>
      (E.moves A s).map (fun mu => .boxChoice q s H target A mu) ++ [.bot]
  | .atom q s H (.diamond target A) =>
      (E.moves (flipCoal A) s).map (fun nu => .diaChoice q s H target A nu) ++ [.top]
  | .boxChoice _ s _ target A mu =>
      (E.moves (flipCoal A) s).map
        (fun nu => .state target (C.tau s (combineCodes C A s mu nu))) ++ [.top]
  | .diaChoice _ s _ target A nu =>
      (E.moves A s).map
        (fun mu => .state target (C.tau s (combineCodes C A s mu nu))) ++ [.bot]
  | .top => [.top]
  | .bot => [.bot]

theorem edge_mem_successorList (E : Listing C) (letter : S → P → Bool)
    {v w : Vertex C p} (he : Edge C p letter v w) :
    w ∈ successorList C p E letter v := by
  cases he with
  | state_support q s H hH => simp [successorList, hH]
  | state_bot q s => simp [successorList]
  | support_atom q s H a hH ha =>
      simp [successorList, (mem_supportAtoms p q (letter s) H hH a).mpr ha]
  | support_top q s H hH => simp [successorList]
  | atom_silent q s H target hH ha => simp [successorList]
  | atom_box_choice q s H target A hH ha mu =>
      simp [successorList, E.moves_complete A s mu]
  | atom_box_bot q s H target A hH ha => simp [successorList]
  | atom_dia_choice q s H target A hH ha nu =>
      simp [successorList, E.moves_complete (flipCoal A) s nu]
  | atom_dia_top q s H target A hH ha => simp [successorList]
  | box_response q s H target A hH ha mu t ht =>
      obtain ⟨nu, _, rfl⟩ := Finset.mem_image.mp ht
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨nu, E.moves_complete _ s nu, rfl⟩
  | box_top q s H target A hH ha mu => simp [successorList]
  | dia_response q s H target A hH ha nu t ht =>
      obtain ⟨mu, _, rfl⟩ := Finset.mem_image.mp ht
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨mu, E.moves_complete _ s mu, rfl⟩
  | dia_bot q s H target A hH ha nu => simp [successorList]
  | top_loop => simp [successorList]
  | bot_loop => simp [successorList]

theorem successorList_edge (E : Listing C) (letter : S → P → Bool)
    (v : Vertex C p) (hv : Valid C p letter v) {w : Vertex C p}
    (hw : w ∈ successorList C p E letter v) : Edge C p letter v w := by
  cases v with
  | state q s =>
      rcases List.mem_append.mp hw with hw | hw
      · obtain ⟨H, hH, rfl⟩ := List.mem_map.mp hw
        exact .state_support q s H ((mem_programSupportList_iff p q (letter s) H).mp hH)
      · have : w = .bot := List.mem_singleton.mp hw
        subst w
        exact .state_bot q s
  | support q s H =>
      rcases List.mem_append.mp hw with hw | hw
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hw
        exact .support_atom q s H a hv ((mem_supportAtoms p q (letter s) H hv a).mp ha)
      · have : w = .top := List.mem_singleton.mp hw
        subst w
        exact .support_top q s H hv
  | atom q s H a =>
      cases a with
      | silent target =>
          have : w = .state target s := List.mem_singleton.mp hw
          subst w
          exact .atom_silent q s H target hv.1 hv.2
      | box target A =>
          rcases List.mem_append.mp hw with hw | hw
          · obtain ⟨mu, _, rfl⟩ := List.mem_map.mp hw
            exact .atom_box_choice q s H target A hv.1 hv.2 mu
          · have : w = .bot := List.mem_singleton.mp hw
            subst w
            exact .atom_box_bot q s H target A hv.1 hv.2
      | diamond target A =>
          rcases List.mem_append.mp hw with hw | hw
          · obtain ⟨nu, _, rfl⟩ := List.mem_map.mp hw
            exact .atom_dia_choice q s H target A hv.1 hv.2 nu
          · have : w = .top := List.mem_singleton.mp hw
            subst w
            exact .atom_dia_top q s H target A hv.1 hv.2
  | boxChoice q s H target A mu =>
      rcases List.mem_append.mp hw with hw | hw
      · obtain ⟨nu, _, rfl⟩ := List.mem_map.mp hw
        exact .box_response q s H target A hv.1 hv.2 mu _
          (Finset.mem_image.mpr ⟨nu, mem_coalitionMoves C _ s nu, rfl⟩)
      · have : w = .top := List.mem_singleton.mp hw
        subst w
        exact .box_top q s H target A hv.1 hv.2 mu
  | diaChoice q s H target A nu =>
      rcases List.mem_append.mp hw with hw | hw
      · obtain ⟨mu, _, rfl⟩ := List.mem_map.mp hw
        exact .dia_response q s H target A hv.1 hv.2 nu _
          (Finset.mem_image.mpr ⟨mu, mem_coalitionMoves C _ s mu, rfl⟩)
      · have : w = .bot := List.mem_singleton.mp hw
        subst w
        exact .dia_bot q s H target A hv.1 hv.2 nu
  | top =>
      have : w = .top := List.mem_singleton.mp hw
      subst w
      exact .top_loop
  | bot =>
      have : w = .bot := List.mem_singleton.mp hw
      subst w
      exact .bot_loop

theorem mem_successorList_iff_edge (E : Listing C) (letter : S → P → Bool)
    (v : Vertex C p) (hv : Valid C p letter v) (w : Vertex C p) :
    w ∈ successorList C p E letter v ↔ Edge C p letter v w :=
  ⟨successorList_edge C p E letter v hv, edge_mem_successorList C p E letter⟩

theorem successors_closed (E : Listing C) (letter : S → P → Bool)
    {v w : Vertex C p} (hv : v ∈ vertices C p E letter)
    (hw : w ∈ successorList C p E letter v) : w ∈ vertices C p E letter :=
  mem_vertices_of_valid C p E letter w (edge_target_valid C p letter
    (successorList_edge C p E letter v (valid_of_mem_vertices C p E letter hv) hw))

theorem successorList_total (E : Listing C) (letter : S → P → Bool)
    (v : Vertex C p) (hv : Valid C p letter v) :
    ∃ w, w ∈ successorList C p E letter v := by
  obtain ⟨w, hw⟩ := valid_has_successor C p letter v hv
  exact ⟨w, edge_mem_successorList C p E letter hw⟩

def edges (E : Listing C) (letter : S → P → Bool) : List (Vertex C p × Vertex C p) :=
  (vertices C p E letter).flatMap fun v => (successorList C p E letter v).map fun w => (v, w)

theorem mem_edges_iff (E : Listing C) (letter : S → P → Bool) (v w : Vertex C p) :
    (v, w) ∈ edges C p E letter ↔ Edge C p letter v w := by
  constructor
  · intro h
    obtain ⟨x, hx, hxy⟩ := List.mem_flatMap.mp h
    obtain ⟨y, hy, heq⟩ := List.mem_map.mp hxy
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact successorList_edge C p E letter _ (valid_of_mem_vertices C p E letter hx) hy
  · intro h
    exact List.mem_flatMap.mpr ⟨v,
      mem_vertices_of_valid C p E letter v (edge_source_valid C p letter h),
      List.mem_map.mpr ⟨w, edge_mem_successorList C p E letter h, rfl⟩⟩

end Path2.OriginEnumeration
