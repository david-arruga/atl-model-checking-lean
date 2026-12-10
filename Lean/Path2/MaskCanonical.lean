import Path2.CountedUnique
import Path2.MaskSupports
import Path2.OriginCanonical

/-! Actual canonical local preparation. Support equality uses counted subset
tests. Atoms are selected from the ordered emitted schema list, then deduplicated
using concrete equality. Raw support order is not substituted for schema order.
Finite sets and semantic coalition functions appear only in specifications.
The counter composes actual callback costs in the inherited source model. -/
namespace Path2.MaskCanonical
open ATLExecutable ACGExecutableTransition ACGFiniteEnumeration ACGFiniteUsedAtoms
open ACGFiniteListCost ACGFinitePreparationPrimitives CoalitionProfile

variable {P : Type} {a : Nat} (p : Program P (Mask a))

def atomErase : Atom (Mask a) (ProgramState p) → OriginArena.ExecAtom (MaskProgram.erased p) :=
  PayloadMap.atom maskCode

theorem atomErase_eq_choice : atomErase p = ConcreteChoices.atomErase (MaskProgram.erased p) := by
  funext x
  cases x <;> rfl

def supportsTimed (c : IndexedProgram.ArrayPrices) (t : IndexedProgram.Table p)
    (keyPrices : MixedRadix.Prices) (equal : Nat) (read : P → Bool × Nat)
    (q : ProgramState p) : List (List (Atom (Mask a) (ProgramState p))) × Nat :=
  let hs := MaskSupports.supportsTimed p c t keyPrices equal read q
  let us := CountedUnique.uniqueTimed
    (CountedUnique.supportEqualTimed (MaskAtom.equalTimed keyPrices equal)) hs.1
  (us.1, hs.2 + us.2 + 1)

theorem supportsTimed_erasure (c : IndexedProgram.ArrayPrices) (t : IndexedProgram.Table p)
    (keyPrices : MixedRadix.Prices) (equal : Nat) (read : P → Bool × Nat)
    (q : ProgramState p) :
    (supportsTimed p c t keyPrices equal read q).1.map (MaskSupports.supportErase p) =
      OriginCanonical.supports (MaskProgram.erased p) q (fun x => (read x).1) := by
  classical
  have h := CountedUnique.uniqueTimed_erasure
    (CountedUnique.supportEqualTimed (MaskAtom.equalTimed keyPrices equal))
    (MaskSupports.supportErase p)
    (CountedUnique.supportEqualTimed_correct (MaskAtom.equalTimed keyPrices equal)
      (PayloadMap.atom maskCode) (MaskAtom.equalTimed_erasure keyPrices equal))
    (MaskSupports.supportsTimed p c t keyPrices equal read q).1
  change (supportsTimed p c t keyPrices equal read q).1.map _ = _ at h
  rw [MaskSupports.supportsTimed_erasure] at h
  exact h

theorem supportsTimed_shape (c : IndexedProgram.ArrayPrices) (t : IndexedProgram.Table p)
    (keyPrices : MixedRadix.Prices) (equal : Nat) (read : P → Bool × Nat)
    (q : ProgramState p) :
    let hs := (supportsTimed p c t keyPrices equal read q).1
    hs.length ≤ 2 ∧ ∀ H ∈ hs, H.length ≤ 2 := by
  have h := MaskSupports.supportsTimed_shape p c t keyPrices equal read q
  exact ⟨(CountedUnique.uniqueTimed_length _ _).trans h.1,
    fun H hH => h.2 H (CountedUnique.uniqueTimed_mem _ _ H hH)⟩

theorem supportsTimed_bound (c : IndexedProgram.ArrayPrices) (t : IndexedProgram.Table p)
    (keyPrices : MixedRadix.Prices) (equal : Nat) (read : P → Bool × Nat)
    (k : Nat) (hk : ∀ x, (read x).2 ≤ k) (q : ProgramState p) :
    (supportsTimed p c t keyPrices equal read q).2 ≤
      c.read + 498 + 5 * a + k + 64 * MaskAtom.equalityBudget keyPrices equal a := by
  have hs := MaskSupports.supportsTimed_shape p c t keyPrices equal read q
  have hc := MaskSupports.supportsTimed_bound p c t keyPrices equal read k hk q
  have hu := CountedUnique.uniqueTimed_bounded_length
    (CountedUnique.supportEqualTimed (MaskAtom.equalTimed keyPrices equal))
    (45 + 8 * MaskAtom.equalityBudget keyPrices equal a) 2
    (MaskSupports.supportsTimed p c t keyPrices equal read q).1
    (fun H hH K hK => CountedUnique.supportEqualTimed_small_bound
      (MaskAtom.equalTimed keyPrices equal) (MaskAtom.equalityBudget keyPrices equal a)
      (MaskAtom.equalTimed_bound keyPrices equal) H K (hs.2 H hH) (hs.2 K hK)) hs.1
  change _ + _ + 1 ≤ _
  omega

def atomsTimed (keyPrices : MixedRadix.Prices) (equal : Nat)
    (ats H : List (Atom (Mask a) (ProgramState p))) :
    List (Atom (Mask a) (ProgramState p)) × Nat :=
  let fs := filterWithTimed (fun x => ListSupports.memberTimed
    (MaskAtom.equalTimed keyPrices equal) x H) ats
  let us := CountedUnique.uniqueTimed (MaskAtom.equalTimed keyPrices equal) fs.1
  (us.1, fs.2 + us.2 + 1)

theorem atomsTimed_erasure (keyPrices : MixedRadix.Prices) (equal : Nat)
    (ats H : List (Atom (Mask a) (ProgramState p))) :
    (atomsTimed p keyPrices equal ats H).1.map (atomErase p) =
      LocalUnique.unique ((ats.map (atomErase p)).filter
        (fun x => decide (x ∈ MaskSupports.supportErase p H))) := by
  classical
  have hm : ∀ x, (ListSupports.memberTimed (MaskAtom.equalTimed keyPrices equal) x H).1 =
      decide (atomErase p x ∈ MaskSupports.supportErase p H) := by
    intro x
    apply Bool.eq_iff_iff.mpr
    have hd : decide (atomErase p x ∈ MaskSupports.supportErase p H) = true ↔
        atomErase p x ∈ MaskSupports.supportErase p H := by rw [decide_eq_true_eq]
    exact (ListSupports.memberTimed_correct (MaskAtom.equalTimed keyPrices equal)
      (atomErase p) (MaskAtom.equalTimed_erasure keyPrices equal) x H).trans hd.symm
  change (CountedUnique.uniqueTimed _ _).1.map _ = _
  rw [CountedUnique.uniqueTimed_erasure _ (atomErase p)
    (MaskAtom.equalTimed_erasure keyPrices equal), filterWithTimed_value]
  simp only [hm]
  rw [ListSupports.map_filter (atomErase p)
    (fun x => decide (x ∈ MaskSupports.supportErase p H)) ats]
  apply congrArg (fun test : OriginArena.ExecAtom (MaskProgram.erased p) → Bool =>
    LocalUnique.unique ((ats.map (atomErase p)).filter test))
  funext x
  exact congrArg (@decide (x ∈ MaskSupports.supportErase p H)) (Subsingleton.elim _ _)

theorem atomsTimed_reference (keyPrices : MixedRadix.Prices) (equal : Nat)
    (q : ProgramState p) (ats H : List (Atom (Mask a) (ProgramState p)))
    (ha : ats.map (atomErase p) = schemaAtomList (resolveRef (MaskProgram.erased p))
      (programSchema flipCoal (MaskProgram.erased p) q)) :
    (atomsTimed p keyPrices equal ats H).1.map (atomErase p) =
      OriginCanonical.atoms (MaskProgram.erased p) q (MaskSupports.supportErase p H) := by
  rw [atomsTimed_erasure, ha]
  rfl

theorem atomsTimed_length (keyPrices : MixedRadix.Prices) (equal : Nat)
    (ats H : List (Atom (Mask a) (ProgramState p))) :
    (atomsTimed p keyPrices equal ats H).1.length ≤ ats.length := by
  apply (CountedUnique.uniqueTimed_length _ _).trans
  rw [filterWithTimed_value]
  exact List.length_filter_le _ _

theorem atomsTimed_erased_nodup (keyPrices : MixedRadix.Prices) (equal : Nat)
    (ats H : List (Atom (Mask a) (ProgramState p))) :
    ((atomsTimed p keyPrices equal ats H).1.map (atomErase p)).Nodup := by
  classical
  rw [atomsTimed_erasure]
  exact LocalUnique.unique_nodup _

theorem atomsTimed_bound (keyPrices : MixedRadix.Prices) (equal : Nat)
    (ats H : List (Atom (Mask a) (ProgramState p)))
    (ha : ats.length ≤ 5) (hH : H.length ≤ 2) :
    (atomsTimed p keyPrices equal ats H).2 ≤
      283 + 35 * MaskAtom.equalityBudget keyPrices equal a := by
  let E := MaskAtom.equalityBudget keyPrices equal a
  have hm : ∀ x, (ListSupports.memberTimed (MaskAtom.equalTimed keyPrices equal) x H).2 ≤
      7 + 2 * E := by
    intro x
    have h := ListSupports.memberTimed_bound (MaskAtom.equalTimed keyPrices equal) E
      (MaskAtom.equalTimed_bound keyPrices equal) x H
    have hn := Nat.mul_le_mul_left (E + 3) hH
    omega
  have hf := filterWithTimed_bound (fun x => ListSupports.memberTimed
    (MaskAtom.equalTimed keyPrices equal) x H) (7 + 2 * E) ats (fun x _ => hm x)
  have hfl : (filterWithTimed (fun x => ListSupports.memberTimed
      (MaskAtom.equalTimed keyPrices equal) x H) ats).1.length ≤ 5 := by
    rw [filterWithTimed_value]
    exact (List.length_filter_le _ _).trans ha
  have hu := CountedUnique.uniqueTimed_bounded_length (MaskAtom.equalTimed keyPrices equal)
    E 5 (filterWithTimed (fun x => ListSupports.memberTimed
      (MaskAtom.equalTimed keyPrices equal) x H) ats).1
    (fun x _ y _ => MaskAtom.equalTimed_bound keyPrices equal x y) hfl
  have hn := Nat.mul_le_mul_left (7 + 2 * E + 4) ha
  change _ + _ + 1 ≤ _
  change _ ≤ 283 + 35 * E
  omega

abbrev Row := List (Atom (Mask a) (ProgramState p)) × List (Atom (Mask a) (ProgramState p))

def rowErase (r : Row p) := (MaskSupports.supportErase p r.1, r.2.map (atomErase p))

def rowsTimed (c : IndexedProgram.ArrayPrices) (t : IndexedProgram.Table p)
    (keyPrices : MixedRadix.Prices) (equal : Nat) (read : P → Bool × Nat)
    (q : ProgramState p) : List (Row p) × Nat :=
  let hs := supportsTimed p c t keyPrices equal read q
  let ats := MaskEmission.atomsTimed p c t q
  let rows := traverseTimed (fun H =>
    let us := atomsTimed p keyPrices equal ats.1 H
    ((H, us.1), us.2 + 1)) hs.1
  (rows.1, hs.2 + ats.2 + rows.2 + 3)

theorem rowsTimed_value (c : IndexedProgram.ArrayPrices) (t : IndexedProgram.Table p)
    (keyPrices : MixedRadix.Prices) (equal : Nat) (read : P → Bool × Nat)
    (q : ProgramState p) :
    (rowsTimed p c t keyPrices equal read q).1 =
      (supportsTimed p c t keyPrices equal read q).1.map (fun H =>
        (H, (atomsTimed p keyPrices equal (MaskEmission.atomsTimed p c t q).1 H).1)) := by
  simp only [rowsTimed, traverseTimed_value]

theorem rowsTimed_erasure (c : IndexedProgram.ArrayPrices) (t : IndexedProgram.Table p)
    (keyPrices : MixedRadix.Prices) (equal : Nat) (read : P → Bool × Nat)
    (q : ProgramState p) :
    (rowsTimed p c t keyPrices equal read q).1.map (rowErase p) =
      (OriginCanonical.supports (MaskProgram.erased p) q (fun x => (read x).1)).map
        (fun H => (H, OriginCanonical.atoms (MaskProgram.erased p) q H)) := by
  have ha : (MaskEmission.atomsTimed p c t q).1.map (atomErase p) =
      schemaAtomList (resolveRef (MaskProgram.erased p))
        (programSchema flipCoal (MaskProgram.erased p) q) := by
    rw [atomErase_eq_choice]
    exact MaskEmission.atomsTimed_erasure p c t q
  have hv := congrArg (fun xs : List (Row p) => xs.map (rowErase p))
    (rowsTimed_value p c t keyPrices equal read q)
  have hs := congrArg
    (fun xs : List (Finset (OriginArena.ExecAtom (MaskProgram.erased p))) =>
      xs.map (fun H => (H, OriginCanonical.atoms (MaskProgram.erased p) q H)))
    (supportsTimed_erasure p c t keyPrices equal read q)
  have hl : ∀ xs : List (List (Atom (Mask a) (ProgramState p))),
      (xs.map (fun H =>
        (H, (atomsTimed p keyPrices equal (MaskEmission.atomsTimed p c t q).1 H).1))).map
          (rowErase p) =
      (xs.map (MaskSupports.supportErase p)).map
        (fun H => (H, OriginCanonical.atoms (MaskProgram.erased p) q H)) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons H xs ih =>
        exact congrArg₂ List.cons
          (congrArg (fun ts : List (OriginArena.ExecAtom (MaskProgram.erased p)) =>
            (MaskSupports.supportErase p H, ts))
            (atomsTimed_reference p keyPrices equal q _ H ha)) ih
  exact hv.trans ((hl _).trans hs)

theorem rowsTimed_shape (c : IndexedProgram.ArrayPrices) (t : IndexedProgram.Table p)
    (keyPrices : MixedRadix.Prices) (equal : Nat) (read : P → Bool × Nat)
    (q : ProgramState p) :
    let rows := (rowsTimed p c t keyPrices equal read q).1
    rows.length ≤ 2 ∧ ∀ r ∈ rows, r.1.length ≤ 2 ∧ r.2.length ≤ 5 := by
  have hs := supportsTimed_shape p c t keyPrices equal read q
  rw [rowsTimed_value]
  refine ⟨by simpa only [List.length_map] using hs.1, ?_⟩
  intro r hr
  obtain ⟨H, hH, rfl⟩ := List.mem_map.mp hr
  exact ⟨hs.2 H hH, (atomsTimed_length p keyPrices equal _ H).trans
    (MaskEmission.atomsTimed_length p c t q)⟩

def rowsBudget (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
    (equal a k : Nat) : Nat :=
  2 * c.read + 1156 + 10 * a + k + 134 * MaskAtom.equalityBudget keyPrices equal a

theorem rowsTimed_bound (c : IndexedProgram.ArrayPrices) (t : IndexedProgram.Table p)
    (keyPrices : MixedRadix.Prices) (equal : Nat) (read : P → Bool × Nat)
    (k : Nat) (hk : ∀ x, (read x).2 ≤ k) (q : ProgramState p) :
    (rowsTimed p c t keyPrices equal read q).2 ≤ rowsBudget c keyPrices equal a k := by
  have hs := supportsTimed_shape p c t keyPrices equal read q
  have hc := supportsTimed_bound p c t keyPrices equal read k hk q
  have ha := MaskEmission.atomsTimed_bound p c t q
  have ht := CountedUnique.traverseTimed_uniform_bound
    (fun H => let us := atomsTimed p keyPrices equal (MaskEmission.atomsTimed p c t q).1 H
      ((H, us.1), us.2 + 1)) (284 + 35 * MaskAtom.equalityBudget keyPrices equal a)
    (supportsTimed p c t keyPrices equal read q).1 (by
      intro H hH
      have h := atomsTimed_bound p keyPrices equal (MaskEmission.atomsTimed p c t q).1 H
        (MaskEmission.atomsTimed_length p c t q) (hs.2 H hH)
      dsimp only
      omega)
  have hn := Nat.mul_le_mul_left (284 + 35 * MaskAtom.equalityBudget keyPrices equal a + 3) hs.1
  change _ + _ + _ + 3 ≤ _
  unfold rowsBudget
  omega

theorem rowsTimed_correct_cost (c : IndexedProgram.ArrayPrices) (t : IndexedProgram.Table p)
    (keyPrices : MixedRadix.Prices) (equal : Nat) (read : P → Bool × Nat)
    (k : Nat) (hk : ∀ x, (read x).2 ≤ k) (q : ProgramState p) :
    let result := rowsTimed p c t keyPrices equal read q
    result.1.map (rowErase p) =
        (OriginCanonical.supports (MaskProgram.erased p) q (fun x => (read x).1)).map
          (fun H => (H, OriginCanonical.atoms (MaskProgram.erased p) q H)) ∧
      result.1.length ≤ 2 ∧ (∀ r ∈ result.1, r.1.length ≤ 2 ∧ r.2.length ≤ 5) ∧
      result.2 ≤ rowsBudget c keyPrices equal a k :=
  ⟨rowsTimed_erasure p c t keyPrices equal read q,
    (rowsTimed_shape p c t keyPrices equal read q).1,
    (rowsTimed_shape p c t keyPrices equal read q).2,
    rowsTimed_bound p c t keyPrices equal read k hk q⟩

end Path2.MaskCanonical
