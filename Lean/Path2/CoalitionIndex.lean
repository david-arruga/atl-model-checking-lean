import Path2.CoalitionEnumeration

/-! The mask key is computed directly from binary digits. No binary radix tuple
or exponent is reconstructed by a query. The capacity computation is separately
instrumented for preparation. Descending enumeration order is proved explicitly. -/
namespace Path2.CoalitionIndex
open MixedRadix MixedRadixEnumeration CoalitionProfile CoalitionEnumeration

def capacityTimed (c : Prices) : Nat → Nat × Nat
  | 0 => (1, 1)
  | a + 1 =>
      let t := capacityTimed c a
      (t.1 * 2, t.2 + c.multiply + 2)

theorem capacityTimed_value (c : Prices) (a : Nat) :
    (capacityTimed c a).1 = 2 ^ a := by
  induction a with
  | zero => rfl
  | succ a ih => simp [capacityTimed, ih, pow_succ]

theorem capacityTimed_cost (c : Prices) (a : Nat) :
    (capacityTimed c a).2 = 1 + (c.multiply + 2) * a := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [capacityTimed, ih, Nat.mul_add, Nat.mul_one]; omega

def maskKeyTimed (c : Prices) : {a : Nat} → Mask a → Fin (2 ^ a) × Nat
  | 0, _ => (⟨0, by simp⟩, 1)
  | a + 1, m =>
      let t := maskKeyTimed c (a := a) m.2
      (⟨m.1.val + 2 * t.1.val, by
        have hm := m.1.isLt
        change m.1.val < 2 at hm
        have ht := t.1.isLt
        rw [pow_succ]
        omega⟩, t.2 + c.multiply + c.add + 4)

theorem maskKeyTimed_value (c : Prices) {a : Nat} (m : Mask a) :
    (maskKeyTimed c m).1.val = (encode (binary a) m).val := by
  induction a with
  | zero => rfl
  | succ a ih =>
      change m.1.val + 2 * (maskKeyTimed c m.2).1.val =
        m.1.val + 2 * (encode (binary a) m.2).val
      exact congrArg (fun k => m.1.val + 2 * k) (ih m.2)

theorem maskKeyTimed_cost (c : Prices) {a : Nat} (m : Mask a) :
    (maskKeyTimed c m).2 = 1 + (c.multiply + c.add + 4) * a := by
  induction a with
  | zero => rfl
  | succ a ih =>
      have ht := ih m.2
      change (maskKeyTimed c m.2).2 + c.multiply + c.add + 4 =
        1 + (c.multiply + c.add + 4) * (a + 1)
      rw [Nat.mul_add, Nat.mul_one]
      omega

theorem loop_encoded_at (c : Prices) {a : Nat} (r : Radices a)
    (k : Nat) (h : k ≤ volume r) (j : Nat) (hj : j < k) :
    (encode r ((loop c r k h).1[j]'(by rw [loop_length]; exact hj))).val =
      k - 1 - j := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
      cases j with
      | zero => simp [loop, decodeTimed_value, encode_decode]
      | succ j =>
          have ht := ih (h := by omega) (j := j) (hj := by omega)
          change (encode r ((loop c r k (by omega)).1[j]'(by
            rw [loop_length]; omega))).val = (k + 1) - 1 - (j + 1)
          rw [ht]
          omega

theorem enumerate_encoded_at (c : Prices) {a : Nat} (r : Radices a)
    (j : Nat) (hj : j < volume r) :
    (encode r ((enumerateTimed c r).1[j]'(by
      rw [enumerateTimed_length]; exact hj))).val = volume r - 1 - j := by
  have h := loop_encoded_at c r (volumeTimed c r).1
    (by rw [volumeTimed_value]) j (by rw [volumeTimed_value]; exact hj)
  simpa only [enumerateTimed, volumeTimed_value] using h

theorem masks_encoded_at (c : Prices) (a j : Nat) (hj : j < 2 ^ a) :
    (encode (binary a) ((masksTimed c a).1[j]'(by
      rw [masksTimed_length]; exact hj))).val = 2 ^ a - 1 - j := by
  have h := enumerate_encoded_at c (binary a) j (by rw [binary_volume]; exact hj)
  simpa only [masksTimed_value, binary_volume] using h

end Path2.CoalitionIndex
