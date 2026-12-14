import Path2.IndexedSolverData

/-!
# Residual edge counts

A list specification counts the successor occurrences that remain. The implementation
maintains these counts by individual decrements.
-/
namespace Path2.RemainingCounters

open IndexedSolverData

def remaining (xs processed : List Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: xs => (if x ∈ processed then 0 else 1) + remaining xs processed

theorem remaining_nil (xs : List Nat) : remaining xs [] = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [remaining, ih, Nat.add_comm]

theorem remaining_cons (xs processed : List Nat) (j : Nat) (hj : j ∉ processed) :
    remaining xs (j :: processed) + xs.count j = remaining xs processed := by
  induction xs with
  | nil => simp [remaining]
  | cons x xs ih =>
      by_cases he : x = j
      · subst x
        simp only [remaining, List.mem_cons, true_or, if_true, if_neg hj, List.count_cons_self]
        omega
      · by_cases hx : x ∈ processed <;>
          simp [remaining, List.count_cons, he, Ne.symm he, hx] at * <;> omega

theorem remaining_zero_iff (xs processed : List Nat) :
    remaining xs processed = 0 ↔ ∀ j ∈ xs, j ∈ processed := by
  induction xs with
  | nil => simp [remaining]
  | cons x xs ih =>
      by_cases hx : x ∈ processed <;> simp [remaining, hx, ih]

theorem remaining_perm (xs a b : List Nat) (h : ∀ j, j ∈ a ↔ j ∈ b) :
    remaining xs a = remaining xs b := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [remaining, h, ih]

def decrement {n : Nat} (d : Degrees n) (i : Fin n) : Degrees n :=
  setDegree d i (degree d i - 1)

theorem decrement_read {n : Nat} (d : Degrees n) (i j : Fin n) :
    degree (decrement d i) j = if i = j then degree d j - 1 else degree d j := by
  simp only [decrement, degree_set]
  split <;> simp_all

theorem decrement_positive {n : Nat} (d : Degrees n) (i : Fin n) (h : 0 < degree d i) :
    degree (decrement d i) i + 1 = degree d i := by
  rw [decrement_read, if_pos rfl]
  omega

theorem decrement_zero_iff {n : Nat} (d : Degrees n) (i : Fin n) (h : 0 < degree d i) :
    degree (decrement d i) i = 0 ↔ degree d i = 1 := by
  have he := decrement_positive d i h
  omega

end Path2.RemainingCounters
