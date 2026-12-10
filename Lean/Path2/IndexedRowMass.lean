import Path2.IndexedAdjacency

/-! Proof-only occurrence mass of actual adjacency rows. Repeated targets count
separately. None of these finite sums is executed by the solver-data builder. -/
namespace Path2.IndexedRowMass

open IndexedAdjacency

def mass {n : Nat} (d : Rows n) : Nat := ∑ i : Fin n, (read d i).length

def prefixMass {n : Nat} (d : Rows n) (k : Nat) : Nat :=
  ∑ i : Fin n, if i.val < k then (read d i).length else 0

theorem prefix_zero {n : Nat} (d : Rows n) : prefixMass d 0 = 0 := by simp [prefixMass]

theorem prefix_full {n : Nat} (d : Rows n) : prefixMass d n = mass d := by
  simp [prefixMass, mass]

theorem prefix_succ {n : Nat} (d : Rows n) (k : Nat) (hk : k < n) :
    prefixMass d (k + 1) = prefixMass d k + (read d ⟨k, hk⟩).length := by
  have h : ∀ i : Fin n,
      (if i.val < k + 1 then (read d i).length else 0) =
      (if i.val < k then (read d i).length else 0) +
        (if i = ⟨k, hk⟩ then (read d i).length else 0) := by
    intro i
    by_cases he : i = ⟨k, hk⟩
    · subst i; simp
    · have hv : i.val ≠ k := fun hval => he (Fin.ext hval)
      by_cases hi : i.val < k
      · simp [he, hi, show i.val < k + 1 by omega]
      · simp [he, hi, show ¬ i.val < k + 1 by omega]
  simp only [prefixMass, h, Finset.sum_add_distrib]
  simp

theorem mass_empty (n : Nat) : mass (empty n) = 0 := by simp [mass, read_empty]

theorem mass_push {n : Nat} (d : Rows n) (i : Fin n) (v : Nat) :
    mass (push d i v) = mass d + 1 := by
  have h : ∀ j : Fin n, (read (push d i v) j).length =
      (read d j).length + if j = i then 1 else 0 := by
    intro j
    by_cases he : i = j
    · subst j; simp [read_push]
    · simp [read_push, he, Ne.symm he]
  simp only [mass, h, Finset.sum_add_distrib]
  simp

theorem scanTimed_mass {n : Nat} (c : Prices) (d : Rows n)
    (es : List (Nat × Nat)) (h : Fits n es) :
    mass (scanTimed c d es h).1 = mass d + es.length := by
  induction es generalizing d with
  | nil => simp [scanTimed]
  | cons e es ih =>
      let i : Fin n := ⟨e.1, h e (by simp)⟩
      have ht : Fits n es := fun a ha => h a (by simp [ha])
      have hc := ih (push d i e.2) ht
      change mass (scanTimed c (push d i e.2) es ht).1 = _
      rw [hc, mass_push, List.length_cons]
      omega

theorem prepareTimed_mass (c : Prices) (n : Nat) (es : List (Nat × Nat)) (h : Fits n es) :
    mass (prepareTimed c n es h).1 = es.length := by
  simp only [prepareTimed, scanTimed_mass, mass_empty, Nat.zero_add]

end Path2.IndexedRowMass
