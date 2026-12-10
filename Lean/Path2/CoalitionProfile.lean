import Path2.MixedRadixEnumeration
import Path2.JointProfile

/-! Binary masks and canonical coalition profiles. Unselected coordinates
have radix one, so there are no duplicate representations to remove.
Semantic function adapters below are not assigned runtime query costs. -/
namespace Path2.CoalitionProfile
open MixedRadix JointProfile ATLExecutable ACGFiniteMoves

def binary (a : Nat) : Radices a := radices (fun _ => 2)
abbrev Mask (a : Nat) := Profile (binary a)

def digitBool (i : Fin 2) : Bool := decide (i.val = 1)
def boolDigit (b : Bool) : Fin 2 := if b then ⟨1, by omega⟩ else ⟨0, by omega⟩

@[simp] theorem digitBool_boolDigit (b : Bool) : digitBool (boolDigit b) = b := by
  cases b <;> rfl

@[simp] theorem boolDigit_digitBool (i : Fin 2) : boolDigit (digitBool i) = i := by
  apply Fin.ext
  have hi := i.isLt
  by_cases h : i.val = 1
  · simp [digitBool, boolDigit, h]
  · have hz : i.val = 0 := by omega
    simp [digitBool, boolDigit, hz]

def maskCode {a : Nat} (m : Mask a) : CoalitionCode (Fin a) :=
  fun i => digitBool (unpack (fun _ => 2) m i)

def packMask {a : Nat} (A : CoalitionCode (Fin a)) : Mask a :=
  pack (fun _ => 2) (fun i => boolDigit (A i))

@[simp] theorem maskCode_packMask {a : Nat} (A : CoalitionCode (Fin a)) :
    maskCode (packMask A) = A := by
  funext i
  simp [maskCode, packMask]

@[simp] theorem packMask_maskCode {a : Nat} (m : Mask a) :
    packMask (maskCode m) = m := by
  unfold packMask maskCode
  simp only [boolDigit_digitBool]
  exact pack_unpack _ m

def maskEquiv (a : Nat) : Mask a ≃ CoalitionCode (Fin a) where
  toFun := maskCode
  invFun := packMask
  left_inv := packMask_maskCode
  right_inv := maskCode_packMask

theorem binary_volume (a : Nat) : volume (binary a) = 2 ^ a := by
  induction a with
  | zero => rfl
  | succ a ih =>
      change volume (binary a) * 2 = 2 ^ (a + 1)
      rw [ih, pow_succ]

/-- Construct the binary radix tuple, charging every pair cell. -/
def binaryTimed : (a : Nat) → Radices a × Nat
  | 0 => (PUnit.unit, 1)
  | a + 1 =>
      let t := binaryTimed a
      ((2, t.1), t.2 + 3)

theorem binaryTimed_value (a : Nat) : (binaryTimed a).1 = binary a := by
  induction a with
  | zero => rfl
  | succ a ih =>
      change (2, (binaryTimed a).1) = (2, binary a)
      exact Prod.ext rfl ih

theorem binaryTimed_cost (a : Nat) : (binaryTimed a).2 = 1 + 3 * a := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [binaryTimed, ih]; omega

def shape : {a : Nat} → Radices a → Mask a → Radices a
  | 0, _, _ => PUnit.unit
  | a + 1, r, m =>
      (if digitBool m.1 then r.1 else 1, shape (a := a) r.2 m.2)

def shapeTimed : {a : Nat} → (r : Radices a) → Mask a → Radices a × Nat
  | 0, _, _ => (PUnit.unit, 1)
  | a + 1, r, m =>
      let t := shapeTimed (a := a) r.2 m.2
      ((if digitBool m.1 then r.1 else 1, t.1), t.2 + 4)

theorem shapeTimed_value {a : Nat} (r : Radices a) (m : Mask a) :
    (shapeTimed r m).1 = shape r m := by
  induction a with
  | zero => rfl
  | succ a ih =>
      exact Prod.ext rfl (ih r.2 m.2)

theorem shapeTimed_cost {a : Nat} (r : Radices a) (m : Mask a) :
    (shapeTimed r m).2 = 1 + 4 * a := by
  induction a with
  | zero => rfl
  | succ a ih =>
      have ht := ih r.2 m.2
      change (shapeTimed r.2 m.2).2 + 4 = 1 + 4 * (a + 1)
      omega

/-- Every concrete coordinate is positive; this is an input contract. -/
def Positive : {a : Nat} → Radices a → Prop
  | 0, _ => True
  | a + 1, r => 1 ≤ r.1 ∧ Positive (a := a) r.2

theorem volume_pos {a : Nat} (r : Radices a) (h : Positive r) :
    1 ≤ volume r := by
  induction a with
  | zero => simp [volume]
  | succ a ih =>
      exact Nat.mul_le_mul (ih r.2 h.2) h.1

theorem shape_volume_le {a : Nat} (r : Radices a) (h : Positive r) (m : Mask a) :
    volume (shape r m) ≤ volume r := by
  induction a with
  | zero => exact Nat.le_refl _
  | succ a ih =>
      change volume (shape r.2 m.2) * (if digitBool m.1 then r.1 else 1) ≤
        volume r.2 * r.1
      apply Nat.mul_le_mul (ih r.2 h.2 m.2)
      split
      · exact Nat.le_refl _
      · exact h.1

theorem shape_radices {a : Nat} (d : Fin a → Nat) (m : Mask a) :
    shape (radices d) m = radices (fun i => if maskCode m i then d i else 1) := by
  induction a with
  | zero => rfl
  | succ a ih =>
      change (if digitBool m.1 then d 0 else 1, shape (radices (fun i => d i.succ)) m.2) =
        (if digitBool m.1 then d 0 else 1,
          radices (fun i => if maskCode m.2 i then d i.succ else 1))
      exact Prod.ext rfl (ih (fun i => d i.succ) m.2)

abbrev Selected {a : Nat} (d : Fin a → Nat) (A : CoalitionCode (Fin a)) :=
  ∀ i : {i : Fin a // A i = true}, Fin (d i.1)

def extend {a : Nat} (d : Fin a → Nat) (A : CoalitionCode (Fin a))
    (p : Selected d A) (i : Fin a) : Fin (if A i then d i else 1) :=
  if h : A i = true then
    ⟨(p ⟨i, h⟩).val, by simpa [h] using (p ⟨i, h⟩).isLt⟩
  else ⟨0, by simp [h]⟩

def restrict {a : Nat} (d : Fin a → Nat) (A : CoalitionCode (Fin a))
    (p : ∀ i, Fin (if A i then d i else 1)) : Selected d A :=
  fun i => ⟨(p i.1).val, by simpa [i.2] using (p i.1).isLt⟩

@[simp] theorem restrict_extend {a : Nat} (d : Fin a → Nat) (A : CoalitionCode (Fin a))
    (p : Selected d A) : restrict d A (extend d A p) = p := by
  funext i
  apply Fin.ext
  simp [restrict, extend, i.2]

@[simp] theorem extend_restrict {a : Nat} (d : Fin a → Nat) (A : CoalitionCode (Fin a))
    (p : ∀ i, Fin (if A i then d i else 1)) : extend d A (restrict d A p) = p := by
  funext i
  apply Fin.ext
  by_cases h : A i = true
  · simp [extend, restrict, h]
  · have hi : (p i).val < 1 := by simpa [h] using (p i).isLt
    simp [extend, h]
    omega

def selectedEquiv {a : Nat} (d : Fin a → Nat) (A : CoalitionCode (Fin a)) :
    (∀ i, Fin (if A i then d i else 1)) ≃ Selected d A where
  toFun := restrict d A
  invFun := extend d A
  left_inv := extend_restrict d A
  right_inv := restrict_extend d A

def moveEquiv {a : Nat} (d : Fin a → Nat) (m : Mask a) :
    Profile (shape (radices d) m) ≃ Selected d (maskCode m) :=
  (Equiv.cast (congrArg Profile (shape_radices d m))).trans
    ((functionEquiv (fun i => if maskCode m i then d i else 1)).symm.trans
      (selectedEquiv d (maskCode m)))

def cgsMoveEquiv {P S : Type} {a : Nat} (C : CGS P (Fin a) S) (s : S) (m : Mask a) :
    Profile (shape (JointProfile.shape C s) m) ≃ CoalitionMoveCode C (maskCode m) s :=
  moveEquiv (fun i => C.num_moves i s) m

theorem cgs_positive {P S : Type} {a : Nat} (C : CGS P (Fin a) S) (s : S) :
    Positive (JointProfile.shape C s) := by
  have hd : ∀ (a : Nat) (d : Fin a → Nat), (∀ i, 1 ≤ d i) → Positive (radices d) := by
    intro a
    induction a with
    | zero => intro d h; trivial
    | succ a ih => intro d h; exact ⟨h 0, ih (fun i => d i.succ) (fun i => h i.succ)⟩
  exact hd a _ (fun i => C.num_moves_pos i s)

end Path2.CoalitionProfile
