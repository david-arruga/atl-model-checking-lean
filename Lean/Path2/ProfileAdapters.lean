import Path2.JointProfile
import Mathlib.Tactic.Ring

/-! Counted bridges for nested profiles. Functional input readers carry their
own counters. The packing recursion charges the successor-index adapter at
every application; no arbitrary callback is assigned a constant cost here.
Radix functions occur only in dependent types, not in runtime queries. -/
namespace Path2.ProfileAdapters
open MixedRadix JointProfile

/-- Access follows the concrete tuple spine to the supplied coordinate. -/
def getTimed : {a : Nat} → (d : Fin a → Nat) →
    Profile (radices d) → (i : Fin a) → Fin (d i) × Nat
  | 0, _, _, i => Fin.elim0 i
  | a + 1, d, p, i => Fin.cases (p.1, 2)
      (fun j => let t := getTimed (a := a) (fun k => d k.succ) p.2 j
                (t.1, t.2 + 3)) i

theorem getTimed_value {a : Nat} (d : Fin a → Nat)
    (p : Profile (radices d)) (i : Fin a) :
    (getTimed d p i).1 = unpack d p i := by
  induction a with
  | zero => exact Fin.elim0 i
  | succ a ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · exact ih (fun k => d k.succ) p.2 j

theorem getTimed_cost {a : Nat} (d : Fin a → Nat)
    (p : Profile (radices d)) (i : Fin a) :
    (getTimed d p i).2 = 2 + 3 * i.val := by
  induction a with
  | zero => exact Fin.elim0 i
  | succ a ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · change (getTimed (fun k => d k.succ) p.2 j).2 + 3 = 2 + 3 * (j.val + 1)
        have ht := ih (fun k => d k.succ) p.2 j
        omega

theorem getTimed_cost_le {a : Nat} (d : Fin a → Nat)
    (p : Profile (radices d)) (i : Fin a) :
    (getTimed d p i).2 ≤ 2 + 3 * a := by
  rw [getTimed_cost]
  have hi := i.isLt
  omega

/-- One retained closure. Evaluation costs are those of getTimed, separately. -/
def viewTimed {a : Nat} (d : Fin a → Nat) (p : Profile (radices d)) :
    ((i : Fin a) → Fin (d i) × Nat) × Nat := (fun i => getTimed d p i, 1)

theorem viewTimed_value {a : Nat} (d : Fin a → Nat) (p : Profile (radices d)) :
    (fun i => ((viewTimed d p).1 i).1) = unpack d p := by
  funext i
  exact getTimed_value d p i

theorem viewTimed_cost {a : Nat} (d : Fin a → Nat) (p : Profile (radices d)) :
    (viewTimed d p).2 = 1 := rfl

/-- Each tail-reader closure adds a successor-index operation to every call. -/
def packTimed : {a : Nat} → (d : Fin a → Nat) →
    ((i : Fin a) → Fin (d i) × Nat) → Profile (radices d) × Nat
  | 0, _, _ => (PUnit.unit, 1)
  | a + 1, d, read =>
      let head := read 0
      let tail := packTimed (a := a) (fun i => d i.succ)
        (fun i => let x := read i.succ; (x.1, x.2 + 1))
      ((head.1, tail.1), head.2 + tail.2 + 5)

theorem packTimed_value {a : Nat} (d : Fin a → Nat)
    (read : (i : Fin a) → Fin (d i) × Nat) :
    (packTimed d read).1 = pack d (fun i => (read i).1) := by
  induction a with
  | zero => rfl
  | succ a ih =>
      exact Prod.ext rfl (ih (fun i => d i.succ)
        (fun i => let x := read i.succ; (x.1, x.2 + 1)))

theorem packTimed_cost_le {a : Nat} (d : Fin a → Nat)
    (read : (i : Fin a) → Fin (d i) × Nat) (b : Nat)
    (hb : ∀ i, (read i).2 ≤ b) :
    (packTimed d read).2 ≤ 1 + (b + 5) * a + a * a := by
  induction a generalizing b with
  | zero => simp [packTimed]
  | succ a ih =>
      have ht := ih (fun i => d i.succ)
        (fun i => let x := read i.succ; (x.1, x.2 + 1)) (b + 1)
        (fun i => Nat.add_le_add_right (hb i.succ) 1)
      have hh := hb 0
      change (read 0).2 +
        (packTimed (fun i => d i.succ)
          (fun i => let x := read i.succ; (x.1, x.2 + 1))).2 + 5 ≤ _
      ring_nf at ht ⊢
      omega

theorem packTimed_roundtrip {a : Nat} (d : Fin a → Nat)
    (p : Profile (radices d)) :
    (packTimed d (viewTimed d p).1).1 = p ∧
    (packTimed d (viewTimed d p).1).2 ≤ 1 + 7 * a + 4 * a * a := by
  constructor
  · rw [packTimed_value, viewTimed_value, pack_unpack]
  · have h := packTimed_cost_le d (viewTimed d p).1 (2 + 3 * a)
        (getTimed_cost_le d p)
    ring_nf at h ⊢
    exact h

end Path2.ProfileAdapters
