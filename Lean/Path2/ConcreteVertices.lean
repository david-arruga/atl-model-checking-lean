import Path2.ConcreteCanonical
import Path2.OriginOccurrenceIndex

/-! Complete concrete vertex enumeration and consecutive position identifiers.
The runtime prepares its indexed Program, signed Program states and dense CGS
states once, and retains source tags, raw supports, mask atoms and tuple choices.
The reference Listing and semantic erasure occur only in specifications.
Prepared model tables and the actual counted label reader remain supplied.
No edges, state directory, solver or complete input/decision cost is asserted. -/
namespace Path2.ConcreteVertices
open ATLExecutable ACGExecutableTransition ACGFiniteEnumeration ACGFiniteMoveVolume
open ACGFiniteListCost ACGFinitePreparationPrimitives CoalitionProfile

variable {P : Type} {a n : Nat} (C : CGS P (Fin a) (Fin n))
variable (p : Program P (Mask a))

inductive Vertex
  | atOrigin (q : ProgramState p) (s : Fin n) (v : ConcreteCanonical.Vertex C p s)
  | top
  | bot

def erase : Vertex C p → OriginArena.Vertex C (MaskProgram.erased p)
  | .atOrigin q s v => ConcreteCanonical.erase C p q s v
  | .top => .top
  | .bot => .bot

def sourceTag : Vertex C p → Option (ProgramState p × Fin n)
  | .atOrigin q s _ => some (q, s)
  | .top | .bot => none

theorem erase_sourceTag (v : Vertex C p) :
    OriginCanonical.sourceTag C (MaskProgram.erased p) (erase C p v) = sourceTag C p v := by
  cases v with
  | top => rfl
  | bot => rfl
  | atOrigin q s v =>
      cases v with
      | state => rfl
      | support H => rfl
      | atom H x => rfl
      | choice H v => cases v <;> rfl

/-- Native signed-state generation; no erased Program is evaluated. -/
def programStatesTimed : List (ProgramState p) × Nat :=
  let is := finRangeTimed p.store.next
  let qs := flatMapTimed (fun i => ([(i, false), (i, true)], 3)) is.1
  (qs.1, is.2 + qs.2 + 1)

theorem programStatesTimed_value :
    (programStatesTimed p).1 =
      (List.finRange p.store.next).flatMap (fun i => [(i, false), (i, true)]) := by
  simp only [programStatesTimed, finRangeTimed_value, flatMapTimed_value]

theorem programStatesTimed_erasure :
    (programStatesTimed p).1 = programStateList (MaskProgram.erased p) := by
  exact programStatesTimed_value p

theorem programStatesTimed_length : (programStatesTimed p).1.length = 2 * p.store.next := by
  rw [programStatesTimed_value]
  simp [List.length_flatMap, Nat.mul_comm]

theorem programStatesTimed_bound : (programStatesTimed p).2 ≤ 3 + 16 * p.store.next := by
  have h := flatMapTimed_bound
    (fun i : Fin p.store.next => ([(i, false), (i, true)], 3)) 3 2
    (finRangeTimed p.store.next).1 (by intro _ _; omega) (by intro _ _; simp)
  simp only [finRangeTimed_value, List.length_finRange] at h
  simp only [programStatesTimed, finRangeTimed_cost, finRangeTimed_value]
  omega

/-- Proof-only volume of the actual dense state traversal. -/
def volume : Nat := ((List.finRange n).map (jointMoveCount C)).sum

theorem volume_eq : volume C = moveVolume C (ConcreteModel.referenceListing C) := rfl

theorem states_le_volume : n ≤ volume C := by
  have h := states_length_le_moveVolume C (ConcreteModel.referenceListing C)
  change (List.finRange n).length ≤ volume C at h
  simpa only [List.length_finRange] using h

theorem one_le_volume : 1 ≤ volume C :=
  OriginOccurrenceIndex.one_le_moveVolume C (ConcreteModel.referenceListing C)

def blockBudget (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
    (equal a k : Nat) : Nat := MaskCanonical.rowsBudget c keyPrices equal a k + 547 + 110 * a

variable {raw : TransitionDirectory.Raw (Fin n) a n}
variable (h : TransitionDirectoryCGS.Represents C raw) (model : ConcreteModel.Table raw)

def stateBlockTimed (c : IndexedProgram.ArrayPrices) (t : IndexedProgram.Table p)
    (keyPrices : MixedRadix.Prices) (equal : Nat) (read : Fin n → P → Bool × Nat)
    (q : ProgramState p) (s : Fin n) : List (Vertex C p) × Nat :=
  let localBlock := ConcreteCanonical.stateBlockTimed C p h model c t keyPrices equal (read s) q s
  let tagged := mapTimed 1 (Vertex.atOrigin q s) localBlock.1
  (tagged.1, localBlock.2 + tagged.2 + 1)

theorem stateBlockTimed_erasure (c : IndexedProgram.ArrayPrices) (t : IndexedProgram.Table p)
    (keyPrices : MixedRadix.Prices) (equal : Nat) (read : Fin n → P → Bool × Nat)
    (q : ProgramState p) (s : Fin n) :
    (stateBlockTimed C p h model c t keyPrices equal read q s).1.map (erase C p) =
      OriginCanonical.stateBlock C (MaskProgram.erased p) (ConcreteModel.referenceListing C)
        (fun s x => (read s x).1) q s := by
  simp only [stateBlockTimed, mapTimed_value, List.map_map]
  change (ConcreteCanonical.stateBlockTimed C p h model c t keyPrices equal (read s) q s).1.map
    (ConcreteCanonical.erase C p q s) = _
  exact ConcreteCanonical.stateBlockTimed_erasure C p h model c t keyPrices equal (read s)
    (ConcreteModel.referenceListing C) (ConcreteModel.referenceListing_aligned C) q s

theorem stateBlockTimed_length (c : IndexedProgram.ArrayPrices) (t : IndexedProgram.Table p)
    (keyPrices : MixedRadix.Prices) (equal : Nat) (read : Fin n → P → Bool × Nat)
    (q : ProgramState p) (s : Fin n) :
    (stateBlockTimed C p h model c t keyPrices equal read q s).1.length ≤ 23 * jointMoveCount C s := by
  simpa only [stateBlockTimed, mapTimed_value, List.length_map] using
    ConcreteCanonical.stateBlockTimed_length C p h model c t keyPrices equal (read s) q s

theorem stateBlockTimed_bound (c : IndexedProgram.ArrayPrices) (t : IndexedProgram.Table p)
    (keyPrices : MixedRadix.Prices) (equal : Nat) (read : Fin n → P → Bool × Nat)
    (k : Nat) (hk : ∀ s x, (read s x).2 ≤ k) (q : ProgramState p) (s : Fin n) :
    (stateBlockTimed C p h model c t keyPrices equal read q s).2 ≤
      blockBudget c keyPrices equal a k * jointMoveCount C s := by
  have hc := ConcreteCanonical.stateBlockTimed_bound C p h model c t keyPrices equal (read s) k (hk s) q s
  have hl := ConcreteCanonical.stateBlockTimed_length C p h model c t keyPrices equal (read s) q s
  have hd := one_le_jointMoveCount C s
  simp only [stateBlockTimed, mapTimed_cost, blockBudget]
  nlinarith

def familyTimed (c : IndexedProgram.ArrayPrices) (t : IndexedProgram.Table p)
    (keyPrices : MixedRadix.Prices) (equal : Nat) (read : Fin n → P → Bool × Nat)
    (qs : List (ProgramState p)) (s : Fin n) : List (Vertex C p) × Nat :=
  flatMapTimed (fun q => stateBlockTimed C p h model c t keyPrices equal read q s) qs

theorem familyTimed_erasure (c : IndexedProgram.ArrayPrices) (t : IndexedProgram.Table p)
    (keyPrices : MixedRadix.Prices) (equal : Nat) (read : Fin n → P → Bool × Nat)
    (qs : List (ProgramState p)) (s : Fin n) :
    (familyTimed C p h model c t keyPrices equal read qs s).1.map (erase C p) =
      qs.flatMap (fun q => OriginCanonical.stateBlock C (MaskProgram.erased p)
        (ConcreteModel.referenceListing C) (fun s x => (read s x).1) q s) := by
  erw [familyTimed, flatMapTimed_value]
  induction qs with
  | nil => rfl
  | cons q qs ih =>
      simp only [List.flatMap_cons, List.map_append]
      exact congrArg₂ List.append (stateBlockTimed_erasure C p h model c t keyPrices equal read q s) ih

theorem familyTimed_length (c : IndexedProgram.ArrayPrices) (t : IndexedProgram.Table p)
    (keyPrices : MixedRadix.Prices) (equal : Nat) (read : Fin n → P → Bool × Nat)
    (qs : List (ProgramState p)) (s : Fin n) :
    (familyTimed C p h model c t keyPrices equal read qs s).1.length ≤
      23 * qs.length * jointMoveCount C s := by
  have hl := CountedUnique.flatMap_length_bound
    (fun q => (stateBlockTimed C p h model c t keyPrices equal read q s).1) qs
    (23 * jointMoveCount C s) (fun q _ => stateBlockTimed_length C p h model c t keyPrices equal read q s)
  simp only [familyTimed, flatMapTimed_value]
  nlinarith

theorem familyTimed_bound (c : IndexedProgram.ArrayPrices) (t : IndexedProgram.Table p)
    (keyPrices : MixedRadix.Prices) (equal : Nat) (read : Fin n → P → Bool × Nat)
    (k : Nat) (hk : ∀ s x, (read s x).2 ≤ k) (qs : List (ProgramState p)) (s : Fin n) :
    (familyTimed C p h model c t keyPrices equal read qs s).2 ≤
      1 + (blockBudget c keyPrices equal a k + 73) * qs.length * jointMoveCount C s := by
  have hf := flatMapTimed_bound (fun q => stateBlockTimed C p h model c t keyPrices equal read q s)
    (blockBudget c keyPrices equal a k * jointMoveCount C s) (23 * jointMoveCount C s) qs
    (fun q _ => stateBlockTimed_bound C p h model c t keyPrices equal read k hk q s)
    (fun q _ => stateBlockTimed_length C p h model c t keyPrices equal read q s)
  have ha := PreparedOrigin.absorb_constant 4 (blockBudget c keyPrices equal a k + 69)
    (jointMoveCount C s) (one_le_jointMoveCount C s)
  have hm := Nat.mul_le_mul_right qs.length ha
  change (flatMapTimed _ qs).2 ≤ _
  nlinarith

def familiesTimed (c : IndexedProgram.ArrayPrices) (t : IndexedProgram.Table p)
    (keyPrices : MixedRadix.Prices) (equal : Nat) (read : Fin n → P → Bool × Nat)
    (qs : List (ProgramState p)) (ss : List (Fin n)) : List (Vertex C p) × Nat :=
  flatMapTimed (familyTimed C p h model c t keyPrices equal read qs) ss

theorem familiesTimed_erasure (c : IndexedProgram.ArrayPrices) (t : IndexedProgram.Table p)
    (keyPrices : MixedRadix.Prices) (equal : Nat) (read : Fin n → P → Bool × Nat)
    (qs : List (ProgramState p)) (ss : List (Fin n)) :
    (familiesTimed C p h model c t keyPrices equal read qs ss).1.map (erase C p) =
      ss.flatMap (fun s => qs.flatMap (fun q => OriginCanonical.stateBlock C (MaskProgram.erased p)
        (ConcreteModel.referenceListing C) (fun s x => (read s x).1) q s)) := by
  erw [familiesTimed, flatMapTimed_value]
  induction ss with
  | nil => rfl
  | cons s ss ih =>
      simp only [List.flatMap_cons, List.map_append]
      exact congrArg₂ List.append (familyTimed_erasure C p h model c t keyPrices equal read qs s) ih

theorem familiesTimed_length (c : IndexedProgram.ArrayPrices) (t : IndexedProgram.Table p)
    (keyPrices : MixedRadix.Prices) (equal : Nat) (read : Fin n → P → Bool × Nat)
    (qs : List (ProgramState p)) (ss : List (Fin n)) :
    (familiesTimed C p h model c t keyPrices equal read qs ss).1.length ≤
      23 * qs.length * (ss.map (jointMoveCount C)).sum :=
  PreparedOrigin.flatMap_weighted_length _ ss (jointMoveCount C) (23 * qs.length)
    (fun s _ => familyTimed_length C p h model c t keyPrices equal read qs s)

theorem familiesTimed_bound (c : IndexedProgram.ArrayPrices) (t : IndexedProgram.Table p)
    (keyPrices : MixedRadix.Prices) (equal : Nat) (read : Fin n → P → Bool × Nat)
    (k : Nat) (hk : ∀ s x, (read s x).2 ≤ k) (qs : List (ProgramState p)) (ss : List (Fin n)) :
    (familiesTimed C p h model c t keyPrices equal read qs ss).2 ≤
      1 + (5 + (blockBudget c keyPrices equal a k + 142) * qs.length) * (ss.map (jointMoveCount C)).sum := by
  apply PreparedOrigin.flatMap_weighted_cost _ ss (jointMoveCount C)
  intro s _
  have hc := familyTimed_bound C p h model c t keyPrices equal read k hk qs s
  have hl := familyTimed_length C p h model c t keyPrices equal read qs s
  have hd := one_le_jointMoveCount C s
  nlinarith

def verticesTimed (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
    (equal : Nat) (read : Fin n → P → Bool × Nat) : List (Vertex C p) × Nat :=
  let t := IndexedProgram.prepareTimed c p
  let qs := programStatesTimed p
  let ss := finRangeTimed n
  let rows := familiesTimed C p h model c t.1 keyPrices equal read qs.1 ss.1
  let vs := appendTimed rows.1 [.top, .bot]
  (vs.1, t.2 + qs.2 + ss.2 + rows.2 + vs.2 + 5)

theorem verticesTimed_erasure (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
    (equal : Nat) (read : Fin n → P → Bool × Nat) :
    (verticesTimed C p h model c keyPrices equal read).1.map (erase C p) =
      OriginCanonical.vertices C (MaskProgram.erased p) (ConcreteModel.referenceListing C)
        (fun s x => (read s x).1) := by
  have he := familiesTimed_erasure C p h model c (IndexedProgram.prepareTimed c p).1
    keyPrices equal read (programStatesTimed p).1 (finRangeTimed n).1
  erw [programStatesTimed_erasure, finRangeTimed_value] at he
  simp only [verticesTimed, appendTimed_value, List.map_append, List.map_cons, List.map_nil]
  erw [programStatesTimed_erasure, finRangeTimed_value]
  exact congrArg (fun xs : List (OriginArena.Vertex C (MaskProgram.erased p)) => xs ++ [.top, .bot]) he

theorem verticesTimed_erased_nodup (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
    (equal : Nat) (read : Fin n → P → Bool × Nat) :
    ((verticesTimed C p h model c keyPrices equal read).1.map (erase C p)).Nodup := by
  erw [verticesTimed_erasure]
  exact OriginCanonical.vertices_nodup C (MaskProgram.erased p) (ConcreteModel.referenceListing C)
    (fun s x => (read s x).1)

theorem nodup_of_map {X Y : Type} (f : X → Y) (xs : List X) (h : (xs.map f).Nodup) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
      have hx := List.nodup_cons.mp h
      refine List.nodup_cons.mpr ⟨?_, ih hx.2⟩
      intro hm
      exact hx.1 (List.mem_map.mpr ⟨x, hm, rfl⟩)

theorem verticesTimed_nodup (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
    (equal : Nat) (read : Fin n → P → Bool × Nat) :
    (verticesTimed C p h model c keyPrices equal read).1.Nodup :=
  nodup_of_map _ _ (verticesTimed_erased_nodup C p h model c keyPrices equal read)

theorem verticesTimed_complete (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
    (equal : Nat) (read : Fin n → P → Bool × Nat) (v : OriginArena.Vertex C (MaskProgram.erased p)) :
    v ∈ (verticesTimed C p h model c keyPrices equal read).1.map (erase C p) ↔
      OriginArena.Valid C (MaskProgram.erased p) (fun s x => (read s x).1) v := by
  erw [verticesTimed_erasure]
  exact OriginCanonical.mem_vertices_iff_valid C (MaskProgram.erased p) (ConcreteModel.referenceListing C)
    (fun s x => (read s x).1) v

theorem verticesTimed_length (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
    (equal : Nat) (read : Fin n → P → Bool × Nat) :
    (verticesTimed C p h model c keyPrices equal read).1.length ≤ 46 * p.store.next * volume C + 2 := by
  have hl := familiesTimed_length C p h model c (IndexedProgram.prepareTimed c p).1
    keyPrices equal read (programStatesTimed p).1 (finRangeTimed n).1
  rw [programStatesTimed_length, finRangeTimed_value] at hl
  change _ ≤ 23 * (2 * p.store.next) * volume C at hl
  simp only [verticesTimed, appendTimed_value, List.length_append, List.length_cons, List.length_nil,
    finRangeTimed_value]
  nlinarith

theorem verticesTimed_bound (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
    (equal : Nat) (read : Fin n → P → Bool × Nat) (k : Nat) (hk : ∀ s x, (read s x).2 ≤ k) :
    (verticesTimed C p h model c keyPrices equal read).2 ≤
      13 + (c.reserveCell + c.push + 19) * p.store.next +
        (10 + (blockBudget c keyPrices equal a k + 211) * (2 * p.store.next)) * volume C := by
  have hp := IndexedProgram.prepareTimed_cost c p
  have hq := programStatesTimed_bound p
  have hc := familiesTimed_bound C p h model c (IndexedProgram.prepareTimed c p).1
    keyPrices equal read k hk (programStatesTimed p).1 (finRangeTimed n).1
  have hl := familiesTimed_length C p h model c (IndexedProgram.prepareTimed c p).1
    keyPrices equal read (programStatesTimed p).1 (finRangeTimed n).1
  rw [programStatesTimed_length, finRangeTimed_value] at hc hl
  have hn := states_le_volume C
  change _ ≤ 1 + (5 + (blockBudget c keyPrices equal a k + 142) * (2 * p.store.next)) * volume C at hc
  change _ ≤ 23 * (2 * p.store.next) * volume C at hl
  simp only [verticesTimed, appendTimed_cost, finRangeTimed_cost, finRangeTimed_value]
  nlinarith

theorem verticesTimed_correct_cost (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
    (equal : Nat) (read : Fin n → P → Bool × Nat) (k : Nat) (hk : ∀ s x, (read s x).2 ≤ k) :
    let result := verticesTimed C p h model c keyPrices equal read
    result.1.map (erase C p) = OriginCanonical.vertices C (MaskProgram.erased p)
        (ConcreteModel.referenceListing C) (fun s x => (read s x).1) ∧
      result.1.Nodup ∧ (result.1.map (erase C p)).Nodup ∧
      result.1.length ≤ 46 * p.store.next * volume C + 2 ∧
      result.2 ≤ 13 + (c.reserveCell + c.push + 19) * p.store.next +
        (10 + (blockBudget c keyPrices equal a k + 211) * (2 * p.store.next)) * volume C :=
  ⟨verticesTimed_erasure C p h model c keyPrices equal read,
    verticesTimed_nodup C p h model c keyPrices equal read,
    verticesTimed_erased_nodup C p h model c keyPrices equal read,
    verticesTimed_length C p h model c keyPrices equal read,
    verticesTimed_bound C p h model c keyPrices equal read k hk⟩

def numberedTimed (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
    (equal : Nat) (read : Fin n → P → Bool × Nat) : List (Nat × Vertex C p) × Nat :=
  let vs := verticesTimed C p h model c keyPrices equal read
  let ids := OriginOccurrenceIndex.numberFromTimed 0 vs.1
  (ids.1, vs.2 + ids.2 + 1)

theorem numberedTimed_erase (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
    (equal : Nat) (read : Fin n → P → Bool × Nat) :
    ((numberedTimed C p h model c keyPrices equal read).1.map Prod.snd).map (erase C p) =
      OriginCanonical.vertices C (MaskProgram.erased p) (ConcreteModel.referenceListing C)
        (fun s x => (read s x).1) := by
  simp only [numberedTimed, OriginOccurrenceIndex.numberFromTimed_erase]
  exact verticesTimed_erasure C p h model c keyPrices equal read

theorem numberedTimed_at (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
    (equal : Nat) (read : Fin n → P → Bool × Nat)
    (i : Fin (verticesTimed C p h model c keyPrices equal read).1.length) :
    (numberedTimed C p h model c keyPrices equal read).1[i.val]? =
      some (i.val, (verticesTimed C p h model c keyPrices equal read).1[i.val]) := by
  simpa only [numberedTimed, OriginOccurrenceIndex.address, Nat.zero_add] using
    OriginOccurrenceIndex.numberFromTimed_at 0 (verticesTimed C p h model c keyPrices equal read).1 i

theorem numberedTimed_length (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
    (equal : Nat) (read : Fin n → P → Bool × Nat) :
    (numberedTimed C p h model c keyPrices equal read).1.length ≤ 46 * p.store.next * volume C + 2 := by
  simp only [numberedTimed, OriginOccurrenceIndex.numberFromTimed_length]
  exact verticesTimed_length C p h model c keyPrices equal read

theorem numberedTimed_bound (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
    (equal : Nat) (read : Fin n → P → Bool × Nat) (k : Nat) (hk : ∀ s x, (read s x).2 ≤ k) :
    (numberedTimed C p h model c keyPrices equal read).2 ≤
      25 + (c.reserveCell + c.push + 19) * p.store.next +
        (10 + (blockBudget c keyPrices equal a k + 326) * (2 * p.store.next)) * volume C := by
  have hc := verticesTimed_bound C p h model c keyPrices equal read k hk
  have hl := verticesTimed_length C p h model c keyPrices equal read
  simp only [numberedTimed, OriginOccurrenceIndex.numberFromTimed_cost]
  nlinarith

theorem compiled_verticesTimed_length (f : Input P (Mask a))
    (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
    (equal : Nat) (read : Fin n → P → Bool × Nat) :
    (verticesTimed C (compileInput f) h model c keyPrices equal read).1.length ≤
      92 * inputNodeCount f * volume C + 2 := by
  have hl := verticesTimed_length C (compileInput f) h model c keyPrices equal read
  have hs := compileInput_linear_states f
  have hr : (compileInput f).store.next ≤ 2 * inputNodeCount f := by omega
  have hm := Nat.mul_le_mul_right (volume C) (Nat.mul_le_mul_left 46 hr)
  nlinarith

theorem compiled_numberedTimed_bound (f : Input P (Mask a))
    (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
    (equal : Nat) (read : Fin n → P → Bool × Nat) (k : Nat) (hk : ∀ s x, (read s x).2 ≤ k) :
    (numberedTimed C (compileInput f) h model c keyPrices equal read).2 ≤
      25 + (2 * (c.reserveCell + c.push + 19) + 10 +
        4 * (blockBudget c keyPrices equal a k + 326)) * inputNodeCount f * volume C := by
  have hc := numberedTimed_bound C (compileInput f) h model c keyPrices equal read k hk
  have hs := compileInput_linear_states f
  have hr : (compileInput f).store.next ≤ 2 * inputNodeCount f := by omega
  have hmr := Nat.mul_le_mul_left (c.reserveCell + c.push + 19) hr
  have hmq := Nat.mul_le_mul_right (volume C)
    (Nat.add_le_add_left (Nat.mul_le_mul_left (blockBudget c keyPrices equal a k + 326) hs) 10)
  have hN := inputNodeCount_pos f
  have hT := one_le_volume C
  have hp := Nat.mul_le_mul_left
    ((c.reserveCell + c.push + 19) * (2 * inputNodeCount f)) hT
  have ht := Nat.mul_le_mul_right (volume C) (Nat.mul_le_mul_left 10 hN)
  simp only [Nat.mul_one] at hp ht
  nlinarith

end Path2.ConcreteVertices
