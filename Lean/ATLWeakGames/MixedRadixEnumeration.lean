import ATLWeakGames.MixedRadix
import Mathlib.Tactic.Ring

/-!
# Enumerating legal tuples

Decode indices in descending order. The traversal charges each decoding operation and
preserves the order of the resulting profiles.
-/
namespace ATLWeakGames.MixedRadixEnumeration
open MixedRadix

def loop (c : Prices) {a : Nat} (r : Radices a) :
    (k : Nat) → k ≤ volume r → List (Profile r) × Nat
  | 0, _ => ([], 1)
  | k + 1, h =>
      let p := decodeTimed c r ⟨k, h⟩
      let t := loop c r k (Nat.le_of_succ_le h)
      (p.1 :: t.1, p.2 + t.2 + 3)

theorem loop_length (c : Prices) {a : Nat} (r : Radices a)
    (k : Nat) (h : k ≤ volume r) : (loop c r k h).1.length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [loop, ih]

theorem loop_mem (c : Prices) {a : Nat} (r : Radices a)
    (k : Nat) (h : k ≤ volume r) (p : Profile r) :
    p ∈ (loop c r k h).1 ↔ (encode r p).val < k := by
  induction k with
  | zero => simp [loop]
  | succ k ih =>
      simp only [loop, List.mem_cons, decodeTimed_value, ih]
      have heq : p = decode r ⟨k, by omega⟩ ↔ (encode r p).val = k := by
        constructor
        · intro hp; subst p; simp
        · intro hp
          have hi : encode r p = (⟨k, by omega⟩ : Fin (volume r)) := Fin.ext hp
          exact (decode_encode r p).symm.trans (congrArg (decode r) hi)
      rw [heq]
      omega

theorem loop_nodup (c : Prices) {a : Nat} (r : Radices a)
    (k : Nat) (h : k ≤ volume r) : (loop c r k h).1.Nodup := by
  induction k with
  | zero => simp [loop]
  | succ k ih =>
      simp only [loop, List.nodup_cons, decodeTimed_value]
      constructor
      · rw [loop_mem]
        simp
      · exact ih (by omega)

theorem loop_cost (c : Prices) {a : Nat} (r : Radices a)
    (k : Nat) (h : k ≤ volume r) :
    (loop c r k h).2 = 1 + (4 + (c.divide + c.modulo + 4) * a) * k := by
  induction k with
  | zero => simp [loop]
  | succ k ih =>
      simp only [loop, decodeTimed_cost, ih]
      ring

def enumerateTimed (c : Prices) {a : Nat} (r : Radices a) :
    List (Profile r) × Nat :=
  let v := volumeTimed c r
  let t := loop c r v.1 (by rw [volumeTimed_value])
  (t.1, v.2 + t.2 + 1)

theorem enumerateTimed_length (c : Prices) {a : Nat} (r : Radices a) :
    (enumerateTimed c r).1.length = volume r := by
  simp [enumerateTimed, loop_length, volumeTimed_value]

theorem enumerateTimed_nodup (c : Prices) {a : Nat} (r : Radices a) :
    (enumerateTimed c r).1.Nodup := by
  exact loop_nodup c r _ _

theorem enumerateTimed_complete (c : Prices) {a : Nat} (r : Radices a)
    (p : Profile r) : p ∈ (enumerateTimed c r).1 := by
  apply (loop_mem c r _ _ p).mpr
  rw [volumeTimed_value]
  exact (encode r p).isLt

theorem enumerateTimed_cost (c : Prices) {a : Nat} (r : Radices a) :
    (enumerateTimed c r).2 = 3 + (c.multiply + 3) * a +
      (4 + (c.divide + c.modulo + 4) * a) * volume r := by
  simp only [enumerateTimed, loop_cost, volumeTimed_value, volumeTimed_cost]
  ring

end ATLWeakGames.MixedRadixEnumeration
