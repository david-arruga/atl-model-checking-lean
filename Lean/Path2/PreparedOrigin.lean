import Path2.IndexedSupports
import Path2.OriginSize
import ACGFiniteAtomPreparationCost

/-!
The actual origin vertex enumeration, now built through one prepared Program
table with explicit counters for local supports, atoms, moves and list work.
Output equality preserves ordering and multiplicity. No global atom/coalition
universe, vertex search or deduplication is executed by this constructor.

The supplied Listing, label callbacks and compiled Program are inputs. Prices
for primitive operations remain abstract; the result is not a backend runtime
or a complete graph/solver cost certificate. Successor correspondence below
is extensional; successor-row construction costs remain a separate obligation.
-/
namespace Path2.PreparedOrigin

open ATLExecutable ACGExecutableTransition ACGFiniteEnumeration ACGFiniteUsedAtoms
open ACGFiniteListCost ACGFinitePreparationPrimitives ACGFiniteMoveVolume
open OriginArena IndexedProgram

theorem absorb_constant (a b d : Nat) (hd : 1 ≤ d) :
    a + b * d ≤ (a + b) * d := by
  have h := Nat.mul_le_mul_left a hd
  nlinarith

theorem flatMap_weighted_cost {X Y : Type} (f : X → List Y × Nat)
    (xs : List X) (w : X → Nat) (k : Nat)
    (h : ∀ x ∈ xs, (f x).2 + 3 * (f x).1.length + 4 ≤ k * w x) :
    (flatMapTimed f xs).2 ≤ 1 + k * (xs.map w).sum := by
  induction xs with
  | nil => simp [flatMapTimed]
  | cons x xs ih =>
      have hx := h x (by simp)
      have ht := ih (fun y hy => h y (by simp [hy]))
      simp only [flatMapTimed, appendTimed_cost, List.map_cons, List.sum_cons, Nat.mul_add]
      omega

theorem flatMap_weighted_length {X Y : Type} (f : X → List Y × Nat)
    (xs : List X) (w : X → Nat) (k : Nat)
    (h : ∀ x ∈ xs, (f x).1.length ≤ k * w x) :
    (flatMapTimed f xs).1.length ≤ k * (xs.map w).sum := by
  induction xs with
  | nil => simp [flatMapTimed]
  | cons x xs ih =>
      have hx := h x (by simp)
      have ht := ih (fun y hy => h y (by simp [hy]))
      simp only [flatMapTimed, appendTimed_value, List.length_append,
        List.map_cons, List.sum_cons, Nat.mul_add]
      omega

def schemaAtomsTimed {P CC R Q : Type} (kResolve : Nat) (resolve : R → Q) :
    Schema P CC R → List (Atom CC Q) × Nat
  | .truth _ | .test _ _ => ([], 1)
  | .silent r => ([.silent (resolve r)], kResolve + 2)
  | .box r A => ([.box (resolve r) A], kResolve + 2)
  | .diamond r A => ([.diamond (resolve r) A], kResolve + 2)
  | .conj f g | .disj f g =>
      let a := schemaAtomsTimed kResolve resolve f
      let b := schemaAtomsTimed kResolve resolve g
      let r := appendTimed a.1 b.1
      (r.1, a.2 + b.2 + r.2 + 3)

theorem schemaAtomsTimed_value {P CC R Q : Type} (k : Nat) (resolve : R → Q)
    (d : Schema P CC R) : (schemaAtomsTimed k resolve d).1 = schemaAtomList resolve d := by
  induction d <;> simp_all [schemaAtomsTimed, schemaAtomList]

theorem schemaAtomsTimed_emit_bound {P CC R Q : Type} (k : Nat) (resolve : R → Q)
    (flip : CC → CC) (neg : R → R) (self : R) (n : Node P CC R) :
    (schemaAtomsTimed k resolve (emit flip neg self n)).2 ≤ 40 + 5 * k := by
  cases n with
  | truth b => simp [emit, schemaAtomsTimed] <;> omega
  | lit b p => simp [emit, schemaAtomsTimed] <;> omega
  | conj f g => simp [emit, schemaAtomsTimed, appendTimed_cost] <;> omega
  | disj f g => simp [emit, schemaAtomsTimed, appendTimed_cost] <;> omega
  | next b A f => cases b <;> simp [emit, schemaAtomsTimed] <;> omega
  | globally b A f => cases b <;> simp [emit, schemaAtomsTimed, appendTimed_cost] <;> omega
  | «until» b A f g =>
      cases b <;> simp [emit, schemaAtomsTimed, appendTimed_cost] <;> omega

structure Prices where
  arrays : ArrayPrices
  support : ACGFiniteProgramSupportCost.Prices
  member : Nat
  moves : Nat

def choiceBudget (c : Prices) : Nat := 7 + c.moves + c.support.flip
def atomsBudget (c : Prices) : Nat :=
  c.arrays.read + 58 + c.support.flip + 5 * c.support.resolve
def supportBlockBudget (c : Prices) : Nat := 100 + 5 * c.member + 5 * choiceBudget c
def stateBlockBudget (c : Prices) : Nat :=
  IndexedSupports.supportBudget c.arrays c.support + atomsBudget c +
    2 * supportBlockBudget c + 78

variable {P Agt S : Type}
variable (C : CGS P Agt S) (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

def atomsTimed (c : Prices) (t : Table p) (q : ProgramState p) :
    List (OriginArena.ExecAtom p) × Nat :=
  let s := schemaTimed c.arrays c.support.flip flipCoal t q
  let a := schemaAtomsTimed c.support.resolve (resolveRef p) s.1
  (a.1, s.2 + a.2 + 1)

theorem atomsTimed_value (c : Prices) (t : Table p) (q : ProgramState p) :
    (atomsTimed p c t q).1 = schemaAtomList (resolveRef p) (programSchema flipCoal p q) := by
  simp only [atomsTimed, schemaAtomsTimed_value, schemaTimed_value]

theorem atomsTimed_bound (c : Prices) (t : Table p) (q : ProgramState p) :
    (atomsTimed p c t q).2 ≤ atomsBudget c := by
  have h := schemaAtomsTimed_emit_bound c.support.resolve (resolveRef p)
    flipCoal negRef (stateRef q) (programNode p q)
  have hs := schemaTimed_cost c.arrays c.support.flip flipCoal t q
  simp only [atomsTimed, schemaTimed_value, programSchema, atomsBudget]
  omega

theorem atomsTimed_length (c : Prices) (t : Table p) (q : ProgramState p) :
    (atomsTimed p c t q).1.length ≤ 5 := by
  rw [atomsTimed_value]
  exact programState_usedAtoms_le_five p q

def choiceTimed (c : Prices) (E : Listing C) (q : ProgramState p) (s : S)
    (H : Finset (OriginArena.ExecAtom p)) : OriginArena.ExecAtom p → List (Vertex C p) × Nat
  | .silent _ => ([], 1)
  | .box target A =>
      let r := mapTimed 1 (fun mu => Vertex.boxChoice q s H target A mu) (E.moves A s)
      (r.1, r.2 + c.moves + 2)
  | .diamond target A =>
      let r := mapTimed 1 (fun nu => Vertex.diaChoice q s H target A nu) (E.moves (flipCoal A) s)
      (r.1, r.2 + c.moves + c.support.flip + 2)

theorem choiceTimed_value (c : Prices) (E : Listing C) (q : ProgramState p) (s : S)
    (H : Finset (OriginArena.ExecAtom p)) (a : OriginArena.ExecAtom p) :
    (choiceTimed C p c E q s H a).1 = OriginEnumeration.choiceVertices C p E q s H a := by
  cases a <;> simp [choiceTimed, OriginEnumeration.choiceVertices]

theorem choiceTimed_bound (c : Prices) (E : Listing C) (q : ProgramState p) (s : S)
    (H : Finset (OriginArena.ExecAtom p)) (a : OriginArena.ExecAtom p) :
    (choiceTimed C p c E q s H a).2 ≤ choiceBudget c * jointMoveCount C s := by
  have hd := one_le_jointMoveCount C s
  have hab := absorb_constant (3 + c.moves + c.support.flip) 4 (jointMoveCount C s) hd
  cases a with
  | silent target => simp only [choiceTimed, choiceBudget]; nlinarith
  | box target A =>
      have hm := OriginSize.moves_length_le_joint C E A s
      simp only [choiceTimed, mapTimed_cost, choiceBudget]
      nlinarith
  | diamond target A =>
      have hm := OriginSize.moves_length_le_joint C E (flipCoal A) s
      simp only [choiceTimed, mapTimed_cost, choiceBudget]
      nlinarith

def atomBlockTimed (c : Prices) (E : Listing C) (q : ProgramState p) (s : S)
    (H : Finset (OriginArena.ExecAtom p)) (a : OriginArena.ExecAtom p) : List (Vertex C p) × Nat :=
  let r := choiceTimed C p c E q s H a
  (.atom q s H a :: r.1, r.2 + 2)

theorem atomBlockTimed_value (c : Prices) (E : Listing C) (q : ProgramState p) (s : S)
    (H : Finset (OriginArena.ExecAtom p)) (a : OriginArena.ExecAtom p) :
    (atomBlockTimed C p c E q s H a).1 = OriginEnumeration.atomBlock C p E q s H a := by
  simp only [atomBlockTimed, choiceTimed_value, OriginEnumeration.atomBlock]

theorem atomBlockTimed_bound (c : Prices) (E : Listing C) (q : ProgramState p) (s : S)
    (H : Finset (OriginArena.ExecAtom p)) (a : OriginArena.ExecAtom p) :
    (atomBlockTimed C p c E q s H a).2 ≤ (choiceBudget c + 2) * jointMoveCount C s := by
  have h := choiceTimed_bound C p c E q s H a
  have hd := one_le_jointMoveCount C s
  simp only [atomBlockTimed]
  nlinarith

/-- The full local schema atom list is shared by every support in this block. -/
def supportBlockTimed (c : Prices) (E : Listing C) (q : ProgramState p) (s : S)
    (atoms : List (OriginArena.ExecAtom p)) (H : Finset (OriginArena.ExecAtom p)) :
    List (Vertex C p) × Nat :=
  let a := filterTimed c.member (fun x => decide (x ∈ H)) atoms
  let r := flatMapTimed (atomBlockTimed C p c E q s H) a.1
  (.support q s H :: r.1, a.2 + r.2 + 2)

theorem supportBlockTimed_value (c : Prices) (E : Listing C) (q : ProgramState p) (s : S)
    (atoms : List (OriginArena.ExecAtom p)) (H : Finset (OriginArena.ExecAtom p))
    (ha : atoms = schemaAtomList (resolveRef p) (programSchema flipCoal p q)) :
    (supportBlockTimed C p c E q s atoms H).1 = OriginEnumeration.supportBlock C p E q s H := by
  simp only [supportBlockTimed, filterTimed_value, flatMapTimed_value, atomBlockTimed_value,
    OriginEnumeration.supportBlock, OriginEnumeration.supportAtoms, ha]

theorem supportBlockTimed_bound (c : Prices) (E : Listing C) (q : ProgramState p) (s : S)
    (atoms : List (OriginArena.ExecAtom p)) (H : Finset (OriginArena.ExecAtom p))
    (ha : atoms.length ≤ 5) :
    (supportBlockTimed C p c E q s atoms H).2 ≤ supportBlockBudget c * jointMoveCount C s := by
  have hf : (filterTimed c.member (fun x => decide (x ∈ H)) atoms).1.length ≤ 5 := by
    rw [filterTimed_value]
    exact (List.length_filter_le _ _).trans ha
  have hr := flatMapTimed_bound (atomBlockTimed C p c E q s H)
    ((choiceBudget c + 2) * jointMoveCount C s) (1 + jointMoveCount C s)
    (filterTimed c.member (fun x => decide (x ∈ H)) atoms).1
    (fun x _ => atomBlockTimed_bound C p c E q s H x)
    (fun x _ => by rw [atomBlockTimed_value]; exact OriginSize.atomBlock_length_le C p E q s H x)
  have hm := Nat.mul_le_mul_left
    ((choiceBudget c + 2) * jointMoveCount C s + 3 * (1 + jointMoveCount C s) + 4) hf
  have hp := Nat.mul_le_mul_left (c.member + 4) ha
  have hab := absorb_constant (59 + 5 * c.member) (5 * choiceBudget c + 25)
    (jointMoveCount C s) (one_le_jointMoveCount C s)
  simp only [supportBlockTimed, filterTimed_cost, supportBlockBudget]
  nlinarith

def stateBlockTimed (c : Prices) (E : Listing C) (t : Table p)
    (letter : S → P → Bool) (q : ProgramState p) (s : S) : List (Vertex C p) × Nat :=
  let hs := IndexedSupports.supportTimed c.arrays c.support t q (letter s)
  let ats := atomsTimed p c t q
  let r := flatMapTimed (supportBlockTimed C p c E q s ats.1) hs.1
  (.state q s :: r.1, hs.2 + ats.2 + r.2 + 3)

theorem stateBlockTimed_value (c : Prices) (E : Listing C) (t : Table p)
    (letter : S → P → Bool) (q : ProgramState p) (s : S) :
    (stateBlockTimed C p c E t letter q s).1 = OriginEnumeration.stateBlock C p E letter q s := by
  simp only [stateBlockTimed, flatMapTimed_value, IndexedSupports.supportTimed_value,
    supportBlockTimed_value C p c E q s _ _ (atomsTimed_value p c t q),
    OriginEnumeration.stateBlock]

theorem stateBlockTimed_bound (c : Prices) (E : Listing C) (t : Table p)
    (letter : S → P → Bool) (q : ProgramState p) (s : S) :
    (stateBlockTimed C p c E t letter q s).2 ≤ stateBlockBudget c * jointMoveCount C s := by
  have hs := IndexedSupports.supportTimed_bound c.arrays c.support t q (letter s)
  have hat := atomsTimed_bound p c t q
  have hh : (IndexedSupports.supportTimed c.arrays c.support t q (letter s)).1.length ≤ 2 := by
    rw [IndexedSupports.supportTimed_value]
    exact ACGFiniteEnumerationSize.programSupportList_length_le_two p q (letter s)
  have hl (H : Finset (OriginArena.ExecAtom p)) :
      (supportBlockTimed C p c E q s (atomsTimed p c t q).1 H).1.length ≤ 11 * jointMoveCount C s := by
    rw [supportBlockTimed_value C p c E q s _ H (atomsTimed_value p c t q)]
    have hb := OriginSize.supportBlock_length_le C p E q s H
    have hd := one_le_jointMoveCount C s
    omega
  have hr := flatMapTimed_bound (supportBlockTimed C p c E q s (atomsTimed p c t q).1)
    (supportBlockBudget c * jointMoveCount C s) (11 * jointMoveCount C s)
    (IndexedSupports.supportTimed c.arrays c.support t q (letter s)).1
    (fun H _ => supportBlockTimed_bound C p c E q s _ H (atomsTimed_length p c t q))
    (fun H _ => hl H)
  have hm := Nat.mul_le_mul_left
    (supportBlockBudget c * jointMoveCount C s + 3 * (11 * jointMoveCount C s) + 4) hh
  have hab := absorb_constant
    (IndexedSupports.supportBudget c.arrays c.support + atomsBudget c + 12)
    (2 * supportBlockBudget c + 66) (jointMoveCount C s) (one_le_jointMoveCount C s)
  simp only [stateBlockTimed, stateBlockBudget]
  nlinarith

def stateFamilyTimed (c : Prices) (E : Listing C) (t : Table p)
    (letter : S → P → Bool) (qs : List (ProgramState p)) (s : S) : List (Vertex C p) × Nat :=
  flatMapTimed (fun q => stateBlockTimed C p c E t letter q s) qs

theorem stateFamilyTimed_length (c : Prices) (E : Listing C) (t : Table p)
    (letter : S → P → Bool) (qs : List (ProgramState p)) (s : S) :
    (stateFamilyTimed C p c E t letter qs s).1.length ≤ 23 * qs.length * jointMoveCount C s := by
  rw [stateFamilyTimed, flatMapTimed_value]
  have h := OriginSize.flatMap_length_le qs (fun q => (stateBlockTimed C p c E t letter q s).1)
    (23 * jointMoveCount C s)
    (fun q _ => by rw [stateBlockTimed_value]; exact OriginSize.stateBlock_length_le C p E letter q s)
  nlinarith

theorem stateFamilyTimed_bound (c : Prices) (E : Listing C) (t : Table p)
    (letter : S → P → Bool) (qs : List (ProgramState p)) (s : S) :
    (stateFamilyTimed C p c E t letter qs s).2 ≤
      1 + (stateBlockBudget c + 73) * qs.length * jointMoveCount C s := by
  have h := flatMapTimed_bound (fun q => stateBlockTimed C p c E t letter q s)
    (stateBlockBudget c * jointMoveCount C s) (23 * jointMoveCount C s) qs
    (fun q _ => stateBlockTimed_bound C p c E t letter q s)
    (fun q _ => by rw [stateBlockTimed_value]; exact OriginSize.stateBlock_length_le C p E letter q s)
  have hab := absorb_constant 4 (stateBlockBudget c + 69)
    (jointMoveCount C s) (one_le_jointMoveCount C s)
  have hm := Nat.mul_le_mul_right qs.length hab
  change (flatMapTimed _ qs).2 ≤ _
  nlinarith

def familiesTimed (c : Prices) (E : Listing C) (t : Table p)
    (letter : S → P → Bool) (qs : List (ProgramState p)) : List (Vertex C p) × Nat :=
  flatMapTimed (stateFamilyTimed C p c E t letter qs) E.states

theorem familiesTimed_length (c : Prices) (E : Listing C) (t : Table p)
    (letter : S → P → Bool) (qs : List (ProgramState p)) :
    (familiesTimed C p c E t letter qs).1.length ≤ 23 * qs.length * moveVolume C E := by
  exact flatMap_weighted_length _ E.states (jointMoveCount C) (23 * qs.length)
    (fun s _ => stateFamilyTimed_length C p c E t letter qs s)

theorem familiesTimed_bound (c : Prices) (E : Listing C) (t : Table p)
    (letter : S → P → Bool) (qs : List (ProgramState p)) :
    (familiesTimed C p c E t letter qs).2 ≤
      1 + (5 + (stateBlockBudget c + 142) * qs.length) * moveVolume C E := by
  apply flatMap_weighted_cost _ E.states (jointMoveCount C)
  intro s _
  have hc := stateFamilyTimed_bound C p c E t letter qs s
  have hl := stateFamilyTimed_length C p c E t letter qs s
  have hd := one_le_jointMoveCount C s
  nlinarith

/-- Program table and signed states are each prepared once. Both concatenation
traversals and the final sink append are charged. -/
def verticesTimed (c : Prices) (E : Listing C) (letter : S → P → Bool) : List (Vertex C p) × Nat :=
  let t := prepareTimed c.arrays p
  let qs := ACGFiniteAtomPreparationCost.programStatesTimed p
  let r := familiesTimed C p c E t.1 letter qs.1
  let v := appendTimed r.1 [.top, .bot]
  (v.1, t.2 + qs.2 + r.2 + v.2 + 4)

theorem verticesTimed_value (c : Prices) (E : Listing C) (letter : S → P → Bool) :
    (verticesTimed C p c E letter).1 = OriginEnumeration.vertices C p E letter := by
  simp only [verticesTimed, appendTimed_value, familiesTimed, stateFamilyTimed,
    flatMapTimed_value, stateBlockTimed_value, ACGFiniteAtomPreparationCost.programStatesTimed_value,
    OriginEnumeration.vertices]

theorem verticesTimed_bound (c : Prices) (E : Listing C) (letter : S → P → Bool) :
    (verticesTimed C p c E letter).2 ≤
      12 + (c.arrays.reserveCell + c.arrays.push + 19) * p.store.next +
        (5 + (stateBlockBudget c + 211) * (programStateList p).length) * moveVolume C E := by
  have hp := prepareTimed_cost c.arrays p
  have hq := ACGFiniteAtomPreparationCost.programStatesTimed_bound p
  have hc := familiesTimed_bound C p c E (prepareTimed c.arrays p).1 letter
    (ACGFiniteAtomPreparationCost.programStatesTimed p).1
  have hl := familiesTimed_length C p c E (prepareTimed c.arrays p).1 letter
    (ACGFiniteAtomPreparationCost.programStatesTimed p).1
  rw [ACGFiniteAtomPreparationCost.programStatesTimed_value] at hc hl
  simp only [verticesTimed, appendTimed_cost, ACGFiniteAtomPreparationCost.programStatesTimed_value]
  nlinarith

theorem compiled_verticesTimed_bound (c : Prices) (f : Input P (CoalitionCode Agt))
    (E : Listing C) (letter : S → P → Bool) :
    (verticesTimed C (compileInput f) c E letter).2 ≤
      12 + (c.arrays.reserveCell + c.arrays.push + 19) * (2 * inputNodeCount f) +
        (5 + (stateBlockBudget c + 211) * (4 * inputNodeCount f)) * moveVolume C E := by
  have h := verticesTimed_bound C (compileInput f) c E letter
  rw [ACGFiniteEnumerationSize.programStateList_length] at h
  have hq := compileInput_linear_states f
  have hr : (compileInput f).store.next ≤ 2 * inputNodeCount f := by omega
  have hmr := Nat.mul_le_mul_left (c.arrays.reserveCell + c.arrays.push + 19) hr
  have hmq := Nat.mul_le_mul_right (moveVolume C E)
    (Nat.add_le_add_left (Nat.mul_le_mul_left (stateBlockBudget c + 211) hq) 5)
  omega

theorem mem_verticesTimed_iff_valid (c : Prices) (E : Listing C) (letter : S → P → Bool)
    (v : Vertex C p) : v ∈ (verticesTimed C p c E letter).1 ↔ Valid C p letter v := by
  rw [verticesTimed_value]
  exact OriginEnumeration.mem_vertices_iff_valid C p E letter v

/-- Only the state/support rows access the Program. Other rows reuse the
unchanged reference move/response code. No row-cost claim is made here. -/
def successorPrepared (c : Prices) (E : Listing C) (t : Table p)
    (letter : S → P → Bool) : Vertex C p → List (Vertex C p)
  | .state q s =>
      (IndexedSupports.supportTimed c.arrays c.support t q (letter s)).1.map
        (fun H => .support q s H) ++ [.bot]
  | .support q s H =>
      ((atomsTimed p c t q).1.filter (fun a => decide (a ∈ H))).map
        (fun a => .atom q s H a) ++ [.top]
  | v => OriginEnumeration.successorList C p E letter v

theorem successorPrepared_value (c : Prices) (E : Listing C) (t : Table p)
    (letter : S → P → Bool) (v : Vertex C p) :
    successorPrepared C p c E t letter v = OriginEnumeration.successorList C p E letter v := by
  cases v <;> simp [successorPrepared, OriginEnumeration.successorList,
    IndexedSupports.supportTimed_value, atomsTimed_value, OriginEnumeration.supportAtoms]

theorem mem_successorPrepared_iff_edge (c : Prices) (E : Listing C) (t : Table p)
    (letter : S → P → Bool) (v : Vertex C p) (hv : Valid C p letter v) (w : Vertex C p) :
    w ∈ successorPrepared C p c E t letter v ↔ Edge C p letter v w := by
  rw [successorPrepared_value]
  exact OriginEnumeration.mem_successorList_iff_edge C p E letter v hv w

end Path2.PreparedOrigin
