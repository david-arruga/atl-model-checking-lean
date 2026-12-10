import Path2.MaskEmission

/-! Actual equality on concrete atoms. Only bounded-state indices, Boolean
polarity, constructor tags and direct concrete mask keys are inspected.
The counter uses the inherited unit Nat/record model and explicit key prices.
Functional coalition erasure occurs only in the specification. -/
namespace Path2.MaskAtom
open ATLExecutable ACGExecutableTransition CoalitionProfile

variable {a n : Nat}

def stateEqualTimed (q r : Fin n × Bool) : Bool × Nat :=
  (decide (q.1.val = r.1.val) && decide (q.2 = r.2), 4)

theorem stateEqualTimed_correct (q r : Fin n × Bool) :
    (stateEqualTimed q r).1 = true ↔ q = r := by
  simp only [stateEqualTimed, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hi, hb⟩
    exact Prod.ext (Fin.ext hi) hb
  · intro h
    cases h
    exact ⟨rfl, rfl⟩

def equalTimed (c : MixedRadix.Prices) (equal : Nat) :
    Atom (Mask a) (Fin n × Bool) → Atom (Mask a) (Fin n × Bool) → Bool × Nat
  | .silent q, .silent r =>
      let s := stateEqualTimed q r
      (s.1, s.2 + 2)
  | .box q m, .box r k | .diamond q m, .diamond r k =>
      let s := stateEqualTimed q r
      let t := MaskAdapters.equalTimed c equal m k
      (s.1 && t.1, s.2 + t.2 + 4)
  | _, _ => (false, 2)

theorem equalTimed_correct (c : MixedRadix.Prices) (equal : Nat)
    (x y : Atom (Mask a) (Fin n × Bool)) :
    (equalTimed c equal x y).1 = true ↔ x = y := by
  cases x <;> cases y <;>
    simp [equalTimed, stateEqualTimed_correct, MaskAdapters.equalTimed_correct]

def equalityBudget (c : MixedRadix.Prices) (equal a : Nat) : Nat :=
  12 + 2 * (c.multiply + c.add + 4) * a + equal

theorem equalTimed_bound (c : MixedRadix.Prices) (equal : Nat)
    (x y : Atom (Mask a) (Fin n × Bool)) :
    (equalTimed c equal x y).2 ≤ equalityBudget c equal a := by
  cases x <;> cases y <;>
    simp [equalTimed, stateEqualTimed, MaskAdapters.equalTimed_cost, equalityBudget] <;> omega

theorem erase_injective : Function.Injective
    (PayloadMap.atom (Q := Fin n × Bool) (maskCode (a := a))) := by
  intro x y h
  cases x with
  | silent q =>
      cases y with
      | silent r => exact congrArg Atom.silent (Atom.silent.inj h)
      | box r k => cases h
      | diamond r k => cases h
  | box q m =>
      cases y with
      | silent r => cases h
      | box r k =>
          have hi := Atom.box.inj h
          have hm := (maskEquiv a).injective hi.2
          cases hi.1
          cases hm
          rfl
      | diamond r k => cases h
  | diamond q m =>
      cases y with
      | silent r => cases h
      | box r k => cases h
      | diamond r k =>
          have hi := Atom.diamond.inj h
          have hm := (maskEquiv a).injective hi.2
          cases hi.1
          cases hm
          rfl

theorem equalTimed_erasure (c : MixedRadix.Prices) (equal : Nat)
    (x y : Atom (Mask a) (Fin n × Bool)) :
    (equalTimed c equal x y).1 = true ↔
      PayloadMap.atom maskCode x = PayloadMap.atom maskCode y := by
  rw [equalTimed_correct]
  constructor
  · intro h
    exact congrArg (PayloadMap.atom maskCode) h
  · intro h
    exact erase_injective (a := a) (n := n) h

end Path2.MaskAtom
