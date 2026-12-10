import Path2.CoalitionProfile

/-! Actual generation of all binary masks and their canonical move lists.
The retained lists share their already computed tails. Source counters include
list cells, tuple construction and arithmetic; backend allocation is not proved.
No lookup, semantic closure evaluation or decision-pipeline cost is claimed. -/
namespace Path2.CoalitionEnumeration
open MixedRadix MixedRadixEnumeration CoalitionProfile
open ATLExecutable ACGFiniteMoves ACGFiniteMoveVolume

private theorem enumeration_cast (c : Prices) {a : Nat} (r t : Radices a)
    (h : r = t) :
    cast (congrArg (fun x => List (Profile x)) h) (enumerateTimed c r).1 =
      (enumerateTimed c t).1 := by
  cases h
  rfl

def masksTimed (c : Prices) (a : Nat) : List (Mask a) × Nat :=
  let sh := binaryTimed a
  let t := enumerateTimed c sh.1
  (cast (congrArg (fun x => List (Profile x)) (binaryTimed_value a)) t.1,
    sh.2 + t.2 + 1)

theorem masksTimed_value (c : Prices) (a : Nat) :
    (masksTimed c a).1 = (enumerateTimed c (binary a)).1 := by
  exact enumeration_cast c _ _ (binaryTimed_value a)

theorem masksTimed_length (c : Prices) (a : Nat) :
    (masksTimed c a).1.length = 2 ^ a := by
  rw [masksTimed_value, enumerateTimed_length, binary_volume]

theorem masksTimed_nodup (c : Prices) (a : Nat) :
    (masksTimed c a).1.Nodup := by
  rw [masksTimed_value]
  exact enumerateTimed_nodup c (binary a)

theorem masksTimed_complete (c : Prices) {a : Nat} (m : Mask a) :
    m ∈ (masksTimed c a).1 := by
  rw [masksTimed_value]
  exact enumerateTimed_complete c (binary a) m

theorem masksTimed_cost (c : Prices) (a : Nat) :
    (masksTimed c a).2 = 5 + (c.multiply + 6) * a +
      (4 + (c.divide + c.modulo + 4) * a) * 2 ^ a := by
  simp only [masksTimed, enumerateTimed_cost, binaryTimed_value, binaryTimed_cost, binary_volume]
  ring

def movesTimed (c : Prices) {a : Nat} (r : Radices a) (m : Mask a) :
    List (Profile (shape r m)) × Nat :=
  let sh := shapeTimed r m
  let t := enumerateTimed c sh.1
  (cast (congrArg (fun x => List (Profile x)) (shapeTimed_value r m)) t.1,
    sh.2 + t.2 + 1)

theorem movesTimed_value (c : Prices) {a : Nat} (r : Radices a) (m : Mask a) :
    (movesTimed c r m).1 = (enumerateTimed c (shape r m)).1 := by
  exact enumeration_cast c _ _ (shapeTimed_value r m)

theorem movesTimed_length (c : Prices) {a : Nat} (r : Radices a) (m : Mask a) :
    (movesTimed c r m).1.length = volume (shape r m) := by
  rw [movesTimed_value, enumerateTimed_length]

theorem movesTimed_nodup (c : Prices) {a : Nat} (r : Radices a) (m : Mask a) :
    (movesTimed c r m).1.Nodup := by
  rw [movesTimed_value]
  exact enumerateTimed_nodup _ _

theorem movesTimed_complete (c : Prices) {a : Nat} (r : Radices a) (m : Mask a)
    (p : Profile (shape r m)) : p ∈ (movesTimed c r m).1 := by
  rw [movesTimed_value]
  exact enumerateTimed_complete _ _ _

theorem movesTimed_cost (c : Prices) {a : Nat} (r : Radices a) (m : Mask a) :
    (movesTimed c r m).2 = 5 + (c.multiply + 7) * a +
      (4 + (c.divide + c.modulo + 4) * a) * volume (shape r m) := by
  simp only [movesTimed, enumerateTimed_cost, shapeTimed_value, shapeTimed_cost]
  ring

/-- A stored mask and its actual generated list, with dependent shape. -/
abbrev Entry {a : Nat} (r : Radices a) := Σ m : Mask a, List (Profile (shape r m))

def generateTimed (c : Prices) {a : Nat} (r : Radices a) :
    List (Mask a) → List (Entry r) × Nat
  | [] => ([], 1)
  | m :: ms =>
      let row := movesTimed c r m
      let tail := generateTimed c r ms
      (⟨m, row.1⟩ :: tail.1, row.2 + tail.2 + 3)

theorem generateTimed_value (c : Prices) {a : Nat} (r : Radices a) (ms : List (Mask a)) :
    (generateTimed c r ms).1 = ms.map (fun m => ⟨m, (movesTimed c r m).1⟩) := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp [generateTimed, ih]

theorem generateTimed_masks (c : Prices) {a : Nat} (r : Radices a) (ms : List (Mask a)) :
    (generateTimed c r ms).1.map Sigma.fst = ms := by
  rw [generateTimed_value, List.map_map]
  change ms.map id = ms
  simp

theorem generateTimed_size_bound (c : Prices) {a : Nat} (r : Radices a)
    (h : Positive r) (ms : List (Mask a)) :
    ((generateTimed c r ms).1.map (fun e => e.2.length)).sum ≤ ms.length * volume r := by
  induction ms with
  | nil => simp [generateTimed]
  | cons m ms ih =>
      have hv := shape_volume_le r h m
      simp only [generateTimed, List.map_cons, List.sum_cons, movesTimed_length,
        List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

theorem generateTimed_unit_bound {a : Nat} (r : Radices a) (h : Positive r)
    (ms : List (Mask a)) :
    (generateTimed unitPrices r ms).2 ≤
      1 + (8 + 8 * a + (4 + 6 * a) * volume r) * ms.length := by
  induction ms with
  | nil => simp [generateTimed]
  | cons m ms ih =>
      have hv := Nat.mul_le_mul_left (4 + 6 * a) (shape_volume_le r h m)
      simp only [generateTimed, movesTimed_cost, unitPrices, List.length_cons,
        Nat.mul_add, Nat.mul_one] at *
      ring_nf at ih hv ⊢
      omega

def allTimed (c : Prices) {a : Nat} (r : Radices a) : List (Entry r) × Nat :=
  let masks := masksTimed c a
  let rows := generateTimed c r masks.1
  (rows.1, masks.2 + rows.2 + 1)

theorem allTimed_masks (c : Prices) {a : Nat} (r : Radices a) :
    (allTimed c r).1.map Sigma.fst = (masksTimed c a).1 := by
  exact generateTimed_masks c r _

theorem allTimed_length (c : Prices) {a : Nat} (r : Radices a) :
    (allTimed c r).1.length = 2 ^ a := by
  have h := congrArg List.length (allTimed_masks c r)
  simpa only [List.length_map, masksTimed_length] using h

theorem allTimed_size_bound (c : Prices) {a : Nat} (r : Radices a) (h : Positive r) :
    ((allTimed c r).1.map (fun e => e.2.length)).sum ≤ 2 ^ a * volume r := by
  have hs := generateTimed_size_bound c r h (masksTimed c a).1
  rw [masksTimed_length] at hs
  exact hs

theorem allTimed_mask_nodup (c : Prices) {a : Nat} (r : Radices a) :
    ((allTimed c r).1.map Sigma.fst).Nodup := by
  rw [allTimed_masks]
  exact masksTimed_nodup c a

theorem allTimed_mask_complete (c : Prices) {a : Nat} (r : Radices a) (m : Mask a) :
    m ∈ (allTimed c r).1.map Sigma.fst := by
  rw [allTimed_masks]
  exact masksTimed_complete c m

theorem allTimed_rows (c : Prices) {a : Nat} (r : Radices a)
    (e : Entry r) (he : e ∈ (allTimed c r).1) :
    e.2.Nodup ∧ e.2.length = volume (shape r e.1) ∧ ∀ p, p ∈ e.2 := by
  change e ∈ (generateTimed c r (masksTimed c a).1).1 at he
  rw [generateTimed_value] at he
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  exact ⟨movesTimed_nodup c r m, movesTimed_length c r m, movesTimed_complete c r m⟩

theorem allTimed_unit_bound {a : Nat} (r : Radices a) (h : Positive r) :
    (allTimed unitPrices r).2 ≤
      7 + 7 * a + (16 + 20 * a) * 2 ^ a * volume r := by
  have hg := generateTimed_unit_bound r h (masksTimed unitPrices a).1
  rw [masksTimed_length] at hg
  have hp := volume_pos r h
  have hx := Nat.mul_le_mul_left ((12 + 14 * a) * 2 ^ a) hp
  simp only [Nat.mul_one] at hx
  have hr : (16 + 20 * a) * 2 ^ a * volume r =
      (12 + 14 * a) * 2 ^ a * volume r +
      ((4 + 6 * a) * volume r) * 2 ^ a := by ring
  rw [hr]
  simp only [allTimed, masksTimed_cost, unitPrices] at *
  simp only [Nat.add_mul] at hg hx ⊢
  ring_nf at hg hx ⊢
  omega

/-- Semantic views of concrete results; mapping/evaluating these closures is
not included in the concrete list counter. -/
def coalitionCodes (c : Prices) (a : Nat) : List (CoalitionCode (Fin a)) :=
  (masksTimed c a).1.map maskCode

theorem coalitionCodes_nodup (c : Prices) (a : Nat) :
    (coalitionCodes c a).Nodup :=
  (masksTimed_nodup c a).map (maskEquiv a).injective

theorem coalitionCodes_complete (c : Prices) {a : Nat} (A : CoalitionCode (Fin a)) :
    A ∈ coalitionCodes c a := by
  apply List.mem_map.mpr
  exact ⟨packMask A, masksTimed_complete c _, maskCode_packMask A⟩

def cgsMoves (c : Prices) {P S : Type} {a : Nat} (C : CGS P (Fin a) S)
    (s : S) (m : Mask a) : List (CoalitionMoveCode C (maskCode m) s) :=
  (movesTimed c (JointProfile.shape C s) m).1.map (cgsMoveEquiv C s m)

theorem cgsMoves_nodup (c : Prices) {P S : Type} {a : Nat} (C : CGS P (Fin a) S)
    (s : S) (m : Mask a) : (cgsMoves c C s m).Nodup :=
  (movesTimed_nodup c _ m).map (cgsMoveEquiv C s m).injective

theorem cgsMoves_complete (c : Prices) {P S : Type} {a : Nat} (C : CGS P (Fin a) S)
    (s : S) (m : Mask a) (p : CoalitionMoveCode C (maskCode m) s) :
    p ∈ cgsMoves c C s m := by
  apply List.mem_map.mpr
  exact ⟨(cgsMoveEquiv C s m).symm p, movesTimed_complete c _ m _,
    (cgsMoveEquiv C s m).apply_symm_apply p⟩

theorem cgsMoves_length (c : Prices) {P S : Type} {a : Nat} (C : CGS P (Fin a) S)
    (s : S) (m : Mask a) :
    (cgsMoves c C s m).length = coalitionMoveCount C (maskCode m) s := by
  simp only [cgsMoves, List.length_map, movesTimed_length]
  have eqv : CoalitionMoveCode C (maskCode m) s ≃
      Fin (volume (shape (JointProfile.shape C s) m)) :=
    (cgsMoveEquiv C s m).symm.trans (profileEquiv _)
  have hc := Fintype.card_congr eqv
  simpa [coalitionMoveCount] using hc.symm

theorem cgs_allTimed_unit_bound {P S : Type} {a : Nat} (C : CGS P (Fin a) S) (s : S) :
    (allTimed unitPrices (JointProfile.shape C s)).2 ≤
      7 + 7 * a + (16 + 20 * a) * 2 ^ a * jointMoveCount C s := by
  have h := allTimed_unit_bound (JointProfile.shape C s) (cgs_positive C s)
  rw [JointProfile.volume_eq_jointMoveCount] at h
  exact h

end Path2.CoalitionEnumeration
