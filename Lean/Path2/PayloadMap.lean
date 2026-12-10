import Path2.PreparedOrigin

/-! Changing only coalition payloads commutes with the occurrence compiler.
These maps are specifications: the concrete runtime need not execute them.
Allocation identifiers, polarity, row order and root are preserved exactly. -/
namespace Path2.PayloadMap
open ATLExecutable ACGExecutableTransition ACGFiniteUsedAtoms

variable {P C D R Q : Type} (g : C → D)

def node : Node P C R → Node P D R
  | .truth b => .truth b
  | .lit b p => .lit b p
  | .conj f h => .conj f h
  | .disj f h => .disj f h
  | .next b A f => .next b (g A) f
  | .globally b A f => .globally b (g A) f
  | .until b A f h => .until b (g A) f h

def schema (g : C → D) : Schema P C R → Schema P D R
  | .truth b => .truth b
  | .test b p => .test b p
  | .silent r => .silent r
  | .box r A => .box r (g A)
  | .diamond r A => .diamond r (g A)
  | .conj f h => .conj (schema g f) (schema g h)
  | .disj f h => .disj (schema g f) (schema g h)

def syntaxMap (g : C → D) : Syntax P C → Syntax P D
  | .truth b => .truth b
  | .lit b p => .lit b p
  | .conj f h => .conj (syntaxMap g f) (syntaxMap g h)
  | .disj f h => .disj (syntaxMap g f) (syntaxMap g h)
  | .next b A f => .next b (g A) (syntaxMap g f)
  | .globally b A f => .globally b (g A) (syntaxMap g f)
  | .until b A f h => .until b (g A) (syntaxMap g f) (syntaxMap g h)

def input (g : C → D) : Input P C → Input P D
  | .top => .top
  | .bot => .bot
  | .prop p => .prop p
  | .neg f => .neg (input g f)
  | .or f h => .or (input g f) (input g h)
  | .ax A f => .ax (g A) (input g f)
  | .ag A f => .ag (g A) (input g f)
  | .au A f h => .au (g A) (input g f) (input g h)

theorem node_refsBelow (bound : Nat) (n : Node P C Ref) :
    refsBelow bound (node g n) ↔ refsBelow bound n := by cases n <;> rfl

def store (s : Store P C) : Store P D where
  next := s.next
  rows := s.rows.map (node g)
  size_ok := by simpa only [List.length_map] using s.size_ok
  valid := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hn
    exact (node_refsBelow g s.next m).mpr (s.valid m hm)

def built {lower : Nat} (b : Built P C lower) : Built P D lower where
  store := store g b.store
  root := b.root
  root_bound := b.root_bound
  grows := b.grows

theorem built_store {lower : Nat} (b : Built P C lower) :
    (built g b).store = store g b.store := rfl

theorem built_root {lower : Nat} (b : Built P C lower) :
    (built g b).root = b.root := rfl

theorem store_empty : store g (emptyStore P C) = emptyStore P D := rfl

theorem push_map (s : Store P C) (n : Node P C Ref) (hn : refsBelow s.next n) :
    pushNode (store g s) (node g n) ((node_refsBelow g s.next n).mpr hn) =
      built g (pushNode s n hn) := rfl

theorem rebase_map {a b : Nat} (h : a ≤ b) (x : Built P C b) :
    rebase h (built g x) = built g (rebase h x) := rfl

theorem auxiliary_map {lower : Nat} (x : Built P C lower) (b : Bool) (A : C) :
    addAuxiliary (built g x) b (g A) = built g (addAuxiliary x b A) := rfl

private theorem store_data_ext (x y : Store P C)
    (hn : x.next = y.next) (hr : x.rows = y.rows) : x = y := by
  cases x
  cases y
  cases hn
  cases hr
  rfl

private theorem built_data_ext {lower : Nat} (x y : Built P C lower)
    (hn : x.store.next = y.store.next) (hr : x.store.rows = y.store.rows)
    (hq : x.root = y.root) : x = y := by
  have hs := store_data_ext x.store y.store hn hr
  cases x
  cases y
  cases hs
  cases hq
  rfl

theorem build_map (f : Syntax P C) (s : Store P C) :
    build (syntaxMap g f) (store g s) = built g (build f s) := by
  induction f generalizing s with
  | truth b => rfl
  | lit b p => rfl
  | conj f h ihf ihh =>
      have hs : (build (syntaxMap g f) (store g s)).store =
          store g (build f s).store := congrArg (fun x => x.store) (ihf s)
      have ht : (build (syntaxMap g h) (build (syntaxMap g f) (store g s)).store).store =
          store g (build h (build f s).store).store :=
        (congrArg (fun t : Store P D => (build (syntaxMap g h) t).store) hs).trans
          (congrArg (fun x => x.store) (ihh (build f s).store))
      have hq : (build (syntaxMap g h) (build (syntaxMap g f) (store g s)).store).root =
          (build h (build f s).store).root :=
        (congrArg (fun t : Store P D => (build (syntaxMap g h) t).root) hs).trans
          (congrArg (fun x => x.root) (ihh (build f s).store))
      apply built_data_ext <;>
        simp only [syntaxMap, build, rebase, pushNode, addAuxiliary] <;>
        simp only [ihf, ht, hq, built_store, built_root] <;>
        rfl
  | disj f h ihf ihh =>
      have hs : (build (syntaxMap g f) (store g s)).store =
          store g (build f s).store := congrArg (fun x => x.store) (ihf s)
      have ht : (build (syntaxMap g h) (build (syntaxMap g f) (store g s)).store).store =
          store g (build h (build f s).store).store :=
        (congrArg (fun t : Store P D => (build (syntaxMap g h) t).store) hs).trans
          (congrArg (fun x => x.store) (ihh (build f s).store))
      have hq : (build (syntaxMap g h) (build (syntaxMap g f) (store g s)).store).root =
          (build h (build f s).store).root :=
        (congrArg (fun t : Store P D => (build (syntaxMap g h) t).root) hs).trans
          (congrArg (fun x => x.root) (ihh (build f s).store))
      apply built_data_ext <;>
        simp only [syntaxMap, build, rebase, pushNode, addAuxiliary] <;>
        simp only [ihf, ht, hq, built_store, built_root] <;>
        rfl
  | next b A f ihf =>
      apply built_data_ext <;>
        simp_all [syntaxMap, build, rebase, pushNode, addAuxiliary, built, store, node]
  | globally b A f ihf =>
      apply built_data_ext <;>
        simp_all [syntaxMap, build, rebase, pushNode, addAuxiliary, built, store, node]
  | «until» b A f h ihf ihh =>
      have hs : (build (syntaxMap g f) (store g s)).store =
          store g (build f s).store := congrArg (fun x => x.store) (ihf s)
      have ht : (build (syntaxMap g h) (build (syntaxMap g f) (store g s)).store).store =
          store g (build h (build f s).store).store :=
        (congrArg (fun t : Store P D => (build (syntaxMap g h) t).store) hs).trans
          (congrArg (fun x => x.store) (ihh (build f s).store))
      have hq : (build (syntaxMap g h) (build (syntaxMap g f) (store g s)).store).root =
          (build h (build f s).store).root :=
        (congrArg (fun t : Store P D => (build (syntaxMap g h) t).root) hs).trans
          (congrArg (fun x => x.root) (ihh (build f s).store))
      apply built_data_ext <;>
        simp only [syntaxMap, build, rebase, pushNode, addAuxiliary] <;>
        simp only [ihf, ht, hq, built_store, built_root] <;>
        rfl

theorem rowsWellFormed_map (rows : List (Node P C Ref)) :
    RowsWellFormed (rows.map (node g)) ↔ RowsWellFormed rows := by
  induction rows with
  | nil => rfl
  | cons n rows ih =>
      simp only [List.map_cons, RowsWellFormed, List.length_map, node_refsBelow, ih]

def program (p : Program P C) : Program P D where
  store := store g p.store
  root := p.root
  root_bound := p.root_bound
  wellFormed := (rowsWellFormed_map g p.store.rows).mpr p.wellFormed

theorem compileProgram_map (f : Syntax P C) :
    compileProgram (syntaxMap g f) = program g (compileProgram f) := by
  have hb : build (syntaxMap g f) (emptyStore P D) =
      built g (build f (emptyStore P C)) := build_map g f (emptyStore P C)
  simp only [compileProgram, hb, built, program]

theorem normalize_map (f : Input P C) (b : Bool) :
    normalizeInput (input g f) b = syntaxMap g (normalizeInput f b) := by
  induction f generalizing b <;> cases b <;>
    simp_all [input, normalizeInput, syntaxMap]

theorem compileInput_map (f : Input P C) :
    compileInput (input g f) = program g (compileInput f) := by
  simp only [compileInput, normalize_map, compileProgram_map]

theorem program_size (p : Program P C) : (program g p).store.next = p.store.next := rfl
theorem program_root (p : Program P C) : (program g p).root = p.root := rfl
theorem program_rows (p : Program P C) :
    (program g p).store.rows = p.store.rows.map (node g) := rfl
theorem initial_map (p : Program P C) : initialState (program g p) = initialState p := rfl
theorem resolve_map (p : Program P C) (r : Ref) :
    resolveRef (program g p) r = resolveRef p r := rfl

theorem lookup_map (rows : List (Node P C Ref)) (i : Nat) :
    lookupRow (rows.map (node g)) i = (lookupRow rows i).map (node g) := by
  induction rows with
  | nil => rfl
  | cons n rows ih =>
      by_cases h : i = rows.length <;> simp [lookupRow, h, ih]

theorem base_map (s : Store P C) (i : Nat) :
    baseNode (store g s) i = node g (baseNode s i) := by
  simp only [baseNode, store, lookup_map]
  cases lookupRow s.rows i <;> rfl

theorem dual_map (n : Node P C Ref) :
    dualNode (node g n) = node g (dualNode n) := by cases n <;> rfl

theorem programNode_map (p : Program P C) (q : ProgramState p) :
    programNode (program g p) q = node g (programNode p q) := by
  simp only [programNode, program, base_map, signedNode]
  cases q.2 <;> simp [dual_map]

theorem accepting_map (p : Program P C) (q : ProgramState p) :
    programAccepting (program g p) q = programAccepting p q := by
  simp only [programAccepting, programNode_map]
  cases programNode p q with
  | truth b => rfl
  | lit b p => rfl
  | conj f h => rfl
  | disj f h => rfl
  | next b A f => rfl
  | globally b A f => cases b <;> rfl
  | «until» b A f h => cases b <;> rfl

theorem emit_map (flipC : C → C) (flipD : D → D)
    (h : ∀ A, g (flipC A) = flipD (g A)) (neg : R → R) (self : R)
    (n : Node P C R) :
    schema g (emit flipC neg self n) = emit flipD neg self (node g n) := by
  cases n with
  | truth b => rfl
  | lit b p => rfl
  | conj f k => rfl
  | disj f k => rfl
  | next b A f => cases b <;> simp [emit, node, schema, h]
  | globally b A f => cases b <;> simp [emit, node, schema, h]
  | «until» b A f k => cases b <;> simp [emit, node, schema, h]

theorem programSchema_map (flipC : C → C) (flipD : D → D)
    (h : ∀ A, g (flipC A) = flipD (g A)) (p : Program P C) (q : ProgramState p) :
    schema g (programSchema flipC p q) = programSchema flipD (program g p) q := by
  simp only [programSchema, programNode_map]
  exact emit_map g flipC flipD h negRef (stateRef q) (programNode p q)

def atom : Atom C Q → Atom D Q
  | .silent q => .silent q
  | .box q A => .box q (g A)
  | .diamond q A => .diamond q (g A)

theorem atoms_map (resolve : R → Q) (s : Schema P C R) :
    (schemaAtomList resolve s).map (atom g) = schemaAtomList resolve (schema g s) := by
  induction s <;> simp_all [schema, schemaAtomList, atom, List.map_append]

end Path2.PayloadMap
