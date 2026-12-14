import ATLWeakGames.OriginCanonical
import ATLWeakGames.OriginOccurrenceIndex

/-!
# Constructing canonical vertex blocks

The construction shares the indexed program and signed states across blocks. Duplicate
removal is local to the short lists of supports and atoms.
-/
namespace ATLWeakGames.CanonicalConstruction

open ATLExecutable ACGExecutableTransition ACGFiniteEnumeration ACGFiniteUsedAtoms
open ACGFiniteListCost ACGFinitePreparationPrimitives ACGFiniteMoveVolume
open OriginArena IndexedProgram LocalUnique

structure Prices where
  base : PreparedOrigin.Prices
  supportEq : Nat
  atomEq : Nat

def supportBudget (c : Prices) : Nat :=
  200 + 5 * c.base.member + 5 * PreparedOrigin.choiceBudget c.base + 25 * (c.atomEq + 8)

def stateBudget (c : Prices) : Nat :=
  IndexedSupports.supportBudget c.base.arrays c.base.support +
    PreparedOrigin.atomsBudget c.base + 2 * supportBudget c + 100 + 4 * (c.supportEq + 8)

variable {P Agt S : Type}
variable (C : CGS P Agt S) (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt]

def supportBlockTimed (c : Prices) (E : Listing C) (q : ProgramState p) (s : S)
    (ats : List (OriginArena.ExecAtom p)) (H : Finset (OriginArena.ExecAtom p)) :
    List (Vertex C p) × Nat :=
  let f := filterTimed c.base.member (fun x => decide (x ∈ H)) ats
  let u := uniqueTimed c.atomEq f.1
  let r := flatMapTimed (PreparedOrigin.atomBlockTimed C p c.base E q s H) u.1
  (.support q s H :: r.1, f.2 + u.2 + r.2 + 3)

theorem supportBlockTimed_value (c : Prices) (E : Listing C) (q : ProgramState p) (s : S)
    (ats : List (OriginArena.ExecAtom p)) (H : Finset (OriginArena.ExecAtom p))
    (ha : ats = schemaAtomList (resolveRef p) (programSchema flipCoal p q)) :
    (supportBlockTimed C p c E q s ats H).1 = OriginCanonical.supportBlock C p E q s H := by
  simp only [supportBlockTimed, filterTimed_value, uniqueTimed_value, flatMapTimed_value,
    PreparedOrigin.atomBlockTimed_value, OriginCanonical.supportBlock, OriginCanonical.atoms,
    OriginEnumeration.supportAtoms, ha]

theorem supportBlockTimed_length (c : Prices) (E : Listing C) (q : ProgramState p) (s : S)
    (ats : List (OriginArena.ExecAtom p)) (H : Finset (OriginArena.ExecAtom p))
      (ha : ats.length ≤ 5) :
    (supportBlockTimed C p c E q s ats H).1.length ≤ 11 * jointMoveCount C s := by
  have hf : (uniqueTimed c.atomEq (filterTimed c.base.member (fun x => decide
    (x ∈ H)) ats).1).1.length ≤ 5 := by
    rw [uniqueTimed_value, filterTimed_value]
    exact (unique_length_le _).trans ((List.length_filter_le _ _).trans ha)
  have hr := OriginSize.flatMap_length_le
    (uniqueTimed c.atomEq (filterTimed c.base.member (fun x => decide (x ∈ H)) ats).1).1
    (fun a => (PreparedOrigin.atomBlockTimed C p c.base E q s H a).1)
    (1 + jointMoveCount C s)
    (fun a _ => by
      rw [PreparedOrigin.atomBlockTimed_value];
      exact OriginSize.atomBlock_length_le C p E q s H a)
  have hm := Nat.mul_le_mul_right (1 + jointMoveCount C s) hf
  have hd := one_le_jointMoveCount C s
  simp only [supportBlockTimed, flatMapTimed_value, List.length_cons]
  nlinarith

theorem supportBlockTimed_bound (c : Prices) (E : Listing C) (q : ProgramState p) (s : S)
    (ats : List (OriginArena.ExecAtom p)) (H : Finset (OriginArena.ExecAtom p))
      (ha : ats.length ≤ 5) :
    (supportBlockTimed C p c E q s ats H).2 ≤ supportBudget c * jointMoveCount C s := by
  have hf : (filterTimed c.base.member (fun x => decide (x ∈ H)) ats).1.length ≤ 5 := by
    rw [filterTimed_value]; exact (List.length_filter_le _ _).trans ha
  have hu := uniqueTimed_bounded_length c.atomEq 5 _ hf
  have hl : (uniqueTimed c.atomEq (filterTimed c.base.member (fun x => decide
    (x ∈ H)) ats).1).1.length ≤ 5 := by
    rw [uniqueTimed_value]; exact (unique_length_le _).trans hf
  have hr := flatMapTimed_bound (PreparedOrigin.atomBlockTimed C p c.base E q s H)
    ((PreparedOrigin.choiceBudget c.base + 2) * jointMoveCount C s) (1 + jointMoveCount C s)
    (uniqueTimed c.atomEq (filterTimed c.base.member (fun x => decide (x ∈ H)) ats).1).1
    (fun a _ => PreparedOrigin.atomBlockTimed_bound C p c.base E q s H a)
    (fun a _ => by
      rw [PreparedOrigin.atomBlockTimed_value];
      exact OriginSize.atomBlock_length_le C p E q s H a)
  have hm := Nat.mul_le_mul_left
    ((PreparedOrigin.choiceBudget c.base + 2) * jointMoveCount C
      s + 3 * (1 + jointMoveCount C s) + 4) hl
  have hp := Nat.mul_le_mul_left (c.base.member + 4) ha
  have hab := PreparedOrigin.absorb_constant (61 + 5 * c.base.member + 25 * (c.atomEq + 8))
    (5 * PreparedOrigin.choiceBudget c.base + 25) (jointMoveCount C s) (one_le_jointMoveCount C s)
  simp only [supportBlockTimed, filterTimed_cost, supportBudget]
  nlinarith

def stateBlockTimed (c : Prices) (E : Listing C) (t : Table p)
    (letter : S → P → Bool) (q : ProgramState p) (s : S) : List (Vertex C p) × Nat :=
  let hs := IndexedSupports.supportTimed c.base.arrays c.base.support t q (letter s)
  let us := uniqueTimed c.supportEq hs.1
  let ats := PreparedOrigin.atomsTimed p c.base t q
  let r := flatMapTimed (supportBlockTimed C p c E q s ats.1) us.1
  (.state q s :: r.1, hs.2 + us.2 + ats.2 + r.2 + 4)

theorem stateBlockTimed_value (c : Prices) (E : Listing C) (t : Table p)
    (letter : S → P → Bool) (q : ProgramState p) (s : S) :
    (stateBlockTimed C p c E t letter q s).1 = OriginCanonical.stateBlock C p E letter q s := by
  simp only [stateBlockTimed, flatMapTimed_value, uniqueTimed_value,
    IndexedSupports.supportTimed_value,
    supportBlockTimed_value C p c E q s _ _ (PreparedOrigin.atomsTimed_value p c.base t q),
    OriginCanonical.stateBlock, OriginCanonical.supports]

theorem stateBlockTimed_length (c : Prices) (E : Listing C) (t : Table p)
    (letter : S → P → Bool) (q : ProgramState p) (s : S) :
    (stateBlockTimed C p c E t letter q s).1.length ≤ 23 * jointMoveCount C s := by
  have hh : (uniqueTimed c.supportEq
      (IndexedSupports.supportTimed c.base.arrays c.base.support t q
        (letter s)).1).1.length ≤ 2 := by
    rw [uniqueTimed_value, IndexedSupports.supportTimed_value]
    exact OriginCanonical.supports_length_le p q (letter s)
  have hr := OriginSize.flatMap_length_le
    (uniqueTimed c.supportEq (IndexedSupports.supportTimed c.base.arrays c.base.support t q
      (letter s)).1).1
    (fun H => (supportBlockTimed C p c E q s (PreparedOrigin.atomsTimed p c.base t q).1 H).1)
    (11 * jointMoveCount C s)
    (fun H _ => supportBlockTimed_length C p c E q s _ H
      (PreparedOrigin.atomsTimed_length p c.base t q))
  have hm := Nat.mul_le_mul_right (11 * jointMoveCount C s) hh
  have hd := one_le_jointMoveCount C s
  simp only [stateBlockTimed, flatMapTimed_value, List.length_cons]
  nlinarith

theorem stateBlockTimed_bound (c : Prices) (E : Listing C) (t : Table p)
    (letter : S → P → Bool) (q : ProgramState p) (s : S) :
    (stateBlockTimed C p c E t letter q s).2 ≤ stateBudget c * jointMoveCount C s := by
  have hs := IndexedSupports.supportTimed_bound c.base.arrays c.base.support t q (letter s)
  have ha := PreparedOrigin.atomsTimed_bound p c.base t q
  have hh : (IndexedSupports.supportTimed c.base.arrays c.base.support t q
    (letter s)).1.length ≤ 2 := by
    rw [IndexedSupports.supportTimed_value]
    exact ACGFiniteEnumerationSize.programSupportList_length_le_two p q (letter s)
  have hu := uniqueTimed_bounded_length c.supportEq 2 _ hh
  have hl : (uniqueTimed c.supportEq
      (IndexedSupports.supportTimed c.base.arrays c.base.support t q
        (letter s)).1).1.length ≤ 2 := by
    rw [uniqueTimed_value]; exact (unique_length_le _).trans hh
  have hr := flatMapTimed_bound (supportBlockTimed C p c E q s
    (PreparedOrigin.atomsTimed p c.base t q).1)
    (supportBudget c * jointMoveCount C s) (11 * jointMoveCount C s)
    (uniqueTimed c.supportEq (IndexedSupports.supportTimed c.base.arrays c.base.support t q
      (letter s)).1).1
    (fun H _ => supportBlockTimed_bound C p c E q s _ H
      (PreparedOrigin.atomsTimed_length p c.base t q))
    (fun H _ => supportBlockTimed_length C p c E q s _ H
      (PreparedOrigin.atomsTimed_length p c.base t q))
  have hm := Nat.mul_le_mul_left
    (supportBudget c * jointMoveCount C s + 3 * (11 * jointMoveCount C s) + 4) hl
  have hab := PreparedOrigin.absorb_constant
    (IndexedSupports.supportBudget c.base.arrays c.base.support + PreparedOrigin.atomsBudget
      c.base +
      14 + 4 * (c.supportEq + 8))
    (2 * supportBudget c + 66) (jointMoveCount C s) (one_le_jointMoveCount C s)
  simp only [stateBlockTimed, stateBudget]
  nlinarith

def familyTimed (c : Prices) (E : Listing C) (t : Table p)
    (letter : S → P → Bool) (qs : List (ProgramState p)) (s : S) : List (Vertex C p) × Nat :=
  flatMapTimed (fun q => stateBlockTimed C p c E t letter q s) qs

theorem familyTimed_length (c : Prices) (E : Listing C) (t : Table p)
    (letter : S → P → Bool) (qs : List (ProgramState p)) (s : S) :
    (familyTimed C p c E t letter qs s).1.length ≤ 23 * qs.length * jointMoveCount C s := by
  rw [familyTimed, flatMapTimed_value]
  have h := OriginSize.flatMap_length_le qs (fun q => (stateBlockTimed C p c E t letter q s).1)
    (23 * jointMoveCount C s) (fun q _ => stateBlockTimed_length C p c E t letter q s)
  nlinarith

theorem familyTimed_bound (c : Prices) (E : Listing C) (t : Table p)
    (letter : S → P → Bool) (qs : List (ProgramState p)) (s : S) :
    (familyTimed C p c E t letter qs s).2 ≤
      1 + (stateBudget c + 73) * qs.length * jointMoveCount C s := by
  have h := flatMapTimed_bound (fun q => stateBlockTimed C p c E t letter q s)
    (stateBudget c * jointMoveCount C s) (23 * jointMoveCount C s) qs
    (fun q _ => stateBlockTimed_bound C p c E t letter q s)
    (fun q _ => stateBlockTimed_length C p c E t letter q s)
  have hab := PreparedOrigin.absorb_constant 4 (stateBudget c + 69)
    (jointMoveCount C s) (one_le_jointMoveCount C s)
  have hm := Nat.mul_le_mul_right qs.length hab
  change (flatMapTimed _ qs).2 ≤ _
  nlinarith

def familiesTimed (c : Prices) (E : Listing C) (t : Table p)
    (letter : S → P → Bool) (qs : List (ProgramState p)) : List (Vertex C p) × Nat :=
  flatMapTimed (familyTimed C p c E t letter qs) E.states

variable [DecidableEq S]

theorem familiesTimed_length (c : Prices) (E : Listing C) (t : Table p)
    (letter : S → P → Bool) (qs : List (ProgramState p)) :
    (familiesTimed C p c E t letter qs).1.length ≤ 23 * qs.length * moveVolume C E :=
  PreparedOrigin.flatMap_weighted_length _ E.states (jointMoveCount C) (23 * qs.length)
    (fun s _ => familyTimed_length C p c E t letter qs s)

theorem familiesTimed_bound (c : Prices) (E : Listing C) (t : Table p)
    (letter : S → P → Bool) (qs : List (ProgramState p)) :
    (familiesTimed C p c E t letter qs).2 ≤
      1 + (5 + (stateBudget c + 142) * qs.length) * moveVolume C E := by
  apply PreparedOrigin.flatMap_weighted_cost _ E.states (jointMoveCount C)
  intro s _
  have hc := familyTimed_bound C p c E t letter qs s
  have hl := familyTimed_length C p c E t letter qs s
  have hd := one_le_jointMoveCount C s
  nlinarith

def verticesTimed (c : Prices) (E : Listing C) (letter : S → P → Bool) : List (Vertex C p) × Nat :=
  let t := prepareTimed c.base.arrays p
  let qs := ACGFiniteAtomPreparationCost.programStatesTimed p
  let r := familiesTimed C p c E t.1 letter qs.1
  let v := appendTimed r.1 [.top, .bot]
  (v.1, t.2 + qs.2 + r.2 + v.2 + 4)

omit [DecidableEq S] in
theorem verticesTimed_value (c : Prices) (E : Listing C) (letter : S → P → Bool) :
    (verticesTimed C p c E letter).1 = OriginCanonical.vertices C p E letter := by
  simp only [verticesTimed, appendTimed_value, familiesTimed, familyTimed,
    flatMapTimed_value, stateBlockTimed_value,
      ACGFiniteAtomPreparationCost.programStatesTimed_value,
    OriginCanonical.vertices]

theorem verticesTimed_length (c : Prices) (E : Listing C) (letter : S → P → Bool) :
    (verticesTimed C p c E letter).1.length ≤
      23 * (programStateList p).length * moveVolume C E + 2 := by
  have hl := familiesTimed_length C p c E (prepareTimed c.base.arrays p).1 letter
    (ACGFiniteAtomPreparationCost.programStatesTimed p).1
  rw [ACGFiniteAtomPreparationCost.programStatesTimed_value] at hl
  simp only [verticesTimed, appendTimed_value, List.length_append,
    List.length_cons, List.length_nil, ACGFiniteAtomPreparationCost.programStatesTimed_value]
  omega

theorem verticesTimed_bound (c : Prices) (E : Listing C) (letter : S → P → Bool) :
    (verticesTimed C p c E letter).2 ≤
      12 + (c.base.arrays.reserveCell + c.base.arrays.push + 19) * p.store.next +
        (5 + (stateBudget c + 211) * (programStateList p).length) * moveVolume C E := by
  have hp := prepareTimed_cost c.base.arrays p
  have hq := ACGFiniteAtomPreparationCost.programStatesTimed_bound p
  have hc := familiesTimed_bound C p c E (prepareTimed c.base.arrays p).1 letter
    (ACGFiniteAtomPreparationCost.programStatesTimed p).1
  have hl := familiesTimed_length C p c E (prepareTimed c.base.arrays p).1 letter
    (ACGFiniteAtomPreparationCost.programStatesTimed p).1
  rw [ACGFiniteAtomPreparationCost.programStatesTimed_value] at hc hl
  simp only [verticesTimed, appendTimed_cost, ACGFiniteAtomPreparationCost.programStatesTimed_value]
  nlinarith

theorem compiled_verticesTimed_linear (c : Prices) (f : Input P (CoalitionCode Agt))
    (E : Listing C) (letter : S → P → Bool) :
    (verticesTimed C (compileInput f) c E letter).2 ≤
      12 + (2 * (c.base.arrays.reserveCell + c.base.arrays.push + 19) + 5 +
        4 * (stateBudget c + 211)) * inputNodeCount f * moveVolume C E := by
  have h := verticesTimed_bound C (compileInput f) c E letter
  rw [ACGFiniteEnumerationSize.programStateList_length] at h
  have hq := compileInput_linear_states f
  have hr : (compileInput f).store.next ≤ 2 * inputNodeCount f := by omega
  have hmr := Nat.mul_le_mul_left (c.base.arrays.reserveCell + c.base.arrays.push + 19) hr
  have hmq := Nat.mul_le_mul_right (moveVolume C E)
    (Nat.add_le_add_left (Nat.mul_le_mul_left (stateBudget c + 211) hq) 5)
  have hN := inputNodeCount_pos f
  have hT := OriginOccurrenceIndex.one_le_moveVolume C E
  have hp := Nat.mul_le_mul_left
    ((c.base.arrays.reserveCell + c.base.arrays.push + 19) * (2 * inputNodeCount f)) hT
  have ht := Nat.mul_le_mul_right (moveVolume C E) (Nat.mul_le_mul_left 5 hN)
  simp only [Nat.mul_one] at hp ht
  nlinarith

end ATLWeakGames.CanonicalConstruction
