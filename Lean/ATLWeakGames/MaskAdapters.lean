import ATLWeakGames.ProfileAdapters
import ATLWeakGames.CoalitionIndex

/-!
# Operations on coalition masks

The implementation complements masks, reads membership bits and packs function views. The
counters separate closure formation from evaluation.
-/
namespace ATLWeakGames.MaskAdapters
open MixedRadix JointProfile CoalitionProfile ATLExecutable

def readTimed {a : Nat} (m : Mask a) (i : Fin a) : Bool × Nat :=
  let x := ProfileAdapters.getTimed (fun _ => 2) m i
  (digitBool x.1, x.2 + 1)

theorem readTimed_value {a : Nat} (m : Mask a) (i : Fin a) :
    (readTimed m i).1 = maskCode m i := by
  exact congrArg digitBool (ProfileAdapters.getTimed_value (fun _ => 2) m i)

theorem readTimed_cost {a : Nat} (m : Mask a) (i : Fin a) :
    (readTimed m i).2 = 3 + 3 * i.val := by
  have ht := ProfileAdapters.getTimed_cost (fun _ => 2) m i
  change (ProfileAdapters.getTimed (fun _ => 2) m i).2 + 1 = _
  omega

def viewTimed {a : Nat} (m : Mask a) : (Fin a → Bool × Nat) × Nat :=
  (readTimed m, 1)

theorem viewTimed_value {a : Nat} (m : Mask a) :
    (fun i => ((viewTimed m).1 i).1) = maskCode m := by
  funext i
  exact readTimed_value m i

theorem viewTimed_cost {a : Nat} (m : Mask a) : (viewTimed m).2 = 1 := rfl

def packTimed {a : Nat} (read : Fin a → Bool × Nat) : Mask a × Nat :=
  let t := ProfileAdapters.packTimed (fun _ => 2)
    (fun i => let x := read i; (boolDigit x.1, x.2 + 2))
  (t.1, t.2 + 1)

theorem packTimed_value {a : Nat} (read : Fin a → Bool × Nat) :
    (packTimed read).1 = packMask (fun i => (read i).1) := by
  exact ProfileAdapters.packTimed_value _ _

theorem packTimed_cost_le {a : Nat} (read : Fin a → Bool × Nat)
    (b : Nat) (hb : ∀ i, (read i).2 ≤ b) :
    (packTimed read).2 ≤ 2 + (b + 7) * a + a * a := by
  have ht := ProfileAdapters.packTimed_cost_le (fun _ => 2)
    (fun i => let x := read i; (boolDigit x.1, x.2 + 2)) (b + 2)
    (fun i => Nat.add_le_add_right (hb i) 2)
  change _ + 1 ≤ _
  ring_nf at ht ⊢
  omega

def flipTimed : {a : Nat} → Mask a → Mask a × Nat
  | 0, _ => (PUnit.unit, 1)
  | a + 1, m =>
      let t := flipTimed (a := a) m.2
      ((boolDigit (!digitBool m.1), t.1), t.2 + 5)

def flip {a : Nat} (m : Mask a) : Mask a := (flipTimed m).1

theorem flip_code {a : Nat} (m : Mask a) :
    maskCode (flip m) = flipCoal (maskCode m) := by
  induction a with
  | zero => funext i; exact Fin.elim0 i
  | succ a ih =>
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact digitBool_boolDigit _
      · exact congrFun (ih m.2) j

theorem flip_involution {a : Nat} (m : Mask a) : flip (flip m) = m := by
  apply (maskEquiv a).injective
  change maskCode (flip (flip m)) = maskCode m
  rw [flip_code, flip_code]
  funext i
  simp [flipCoal]

theorem flipTimed_cost {a : Nat} (m : Mask a) :
    (flipTimed m).2 = 1 + 5 * a := by
  induction a with
  | zero => rfl
  | succ a ih =>
      change (flipTimed m.2).2 + 5 = _
      have ht := ih m.2
      omega

/-- Mask equality is decided by comparing keys. -/
def equalTimed (c : Prices) (equal : Nat) {a : Nat} (m k : Mask a) : Bool × Nat :=
  let x := CoalitionIndex.maskKeyTimed c m
  let y := CoalitionIndex.maskKeyTimed c k
  (decide (x.1.val = y.1.val), x.2 + y.2 + equal + 2)

theorem equalTimed_correct (c : Prices) (equal : Nat) {a : Nat} (m k : Mask a) :
    (equalTimed c equal m k).1 = true ↔ m = k := by
  simp only [equalTimed, decide_eq_true_eq, CoalitionIndex.maskKeyTimed_value]
  constructor
  · intro h
    exact encode_injective (binary a) (Fin.ext h)
  · intro h; cases h; rfl

theorem equalTimed_cost (c : Prices) (equal : Nat) {a : Nat} (m k : Mask a) :
    (equalTimed c equal m k).2 = 4 + 2 * (c.multiply + c.add + 4) * a + equal := by
  simp only [equalTimed, CoalitionIndex.maskKeyTimed_cost]
  ring

end ATLWeakGames.MaskAdapters
