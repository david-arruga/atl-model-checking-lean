import Path2.LocalUnique
import Path2.ListSupports

/-! First-occurrence deduplication using an actual timed equality callback.
The erasure may identify different concrete representations. All filtering and
callback work is counted; no semantic equality is executed by the algorithm.
The quadratic generic bound is used only on compiler-local bounded lists. -/
namespace Path2.CountedUnique
open ACGFinitePreparationPrimitives ACGFiniteListCost

variable {α β : Type}

def differentTimed (eq : α → α → Bool × Nat) (x y : α) : Bool × Nat :=
  let t := eq x y
  (!t.1, t.2 + 1)

theorem differentTimed_value [DecidableEq β] (eq : α → α → Bool × Nat)
    (e : α → β) (he : ∀ x y, (eq x y).1 = true ↔ e x = e y) (x y : α) :
    (differentTimed eq x y).1 = decide (e x ≠ e y) := by
  have h := he x y
  cases hv : (eq x y).1 <;> simp_all [differentTimed]

def uniqueTimed (eq : α → α → Bool × Nat) : List α → List α × Nat
  | [] => ([], 1)
  | x :: xs =>
      let r := uniqueTimed eq xs
      let f := filterWithTimed (fun y => differentTimed eq y x) r.1
      (x :: f.1, r.2 + f.2 + 3)

theorem uniqueTimed_mem (eq : α → α → Bool × Nat) (xs : List α) :
    ∀ x ∈ (uniqueTimed eq xs).1, x ∈ xs := by
  induction xs with
  | nil => simp [uniqueTimed]
  | cons y ys ih =>
      intro x hx
      simp only [uniqueTimed, List.mem_cons, filterWithTimed_value, List.mem_filter] at hx
      rcases hx with rfl | ⟨h, _⟩
      · simp
      · exact List.mem_cons_of_mem y (ih x h)

theorem uniqueTimed_length (eq : α → α → Bool × Nat) (xs : List α) :
    (uniqueTimed eq xs).1.length ≤ xs.length := by
  induction xs with
  | nil => simp [uniqueTimed]
  | cons x xs ih =>
      have hf := List.length_filter_le
        (fun y => (differentTimed eq y x).1) (uniqueTimed eq xs).1
      simp only [uniqueTimed, filterWithTimed_value, List.length_cons]
      omega

theorem uniqueTimed_erasure [DecidableEq β] (eq : α → α → Bool × Nat)
    (e : α → β) (he : ∀ x y, (eq x y).1 = true ↔ e x = e y) (xs : List α) :
    (uniqueTimed eq xs).1.map e = LocalUnique.unique (xs.map e) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [uniqueTimed, filterWithTimed_value, List.map_cons,
        differentTimed_value eq e he, LocalUnique.unique]
      rw [ListSupports.map_filter e (fun y => decide (y ≠ e x)), ih]

theorem uniqueTimed_erased_nodup [DecidableEq β] (eq : α → α → Bool × Nat)
    (e : α → β) (he : ∀ x y, (eq x y).1 = true ↔ e x = e y) (xs : List α) :
    ((uniqueTimed eq xs).1.map e).Nodup := by
  rw [uniqueTimed_erasure eq e he]
  exact LocalUnique.unique_nodup _

theorem uniqueTimed_bound (eq : α → α → Bool × Nat) (b : Nat) (xs : List α)
    (hb : ∀ x ∈ xs, ∀ y ∈ xs, (eq x y).2 ≤ b) :
    (uniqueTimed eq xs).2 ≤ 1 + (b + 9) * xs.length * xs.length := by
  induction xs with
  | nil => simp [uniqueTimed]
  | cons x xs ih =>
      have ht := ih (fun y hy z hz => hb y (by simp [hy]) z (by simp [hz]))
      have hf := filterWithTimed_bound (fun y => differentTimed eq y x) (b + 1)
        (uniqueTimed eq xs).1 (by
          intro y hy
          have h := hb y (List.mem_cons_of_mem x (uniqueTimed_mem eq xs y hy)) x (by simp)
          change (eq y x).2 + 1 ≤ b + 1
          omega)
      have hl := Nat.mul_le_mul_left (b + 1 + 4) (uniqueTimed_length eq xs)
      simp only [uniqueTimed, List.length_cons]
      nlinarith

theorem uniqueTimed_bounded_length (eq : α → α → Bool × Nat) (b n : Nat)
    (xs : List α) (hb : ∀ x ∈ xs, ∀ y ∈ xs, (eq x y).2 ≤ b)
    (hl : xs.length ≤ n) :
    (uniqueTimed eq xs).2 ≤ 1 + (b + 9) * n * n := by
  have h := uniqueTimed_bound eq b xs hb
  have hm := Nat.mul_le_mul (Nat.mul_le_mul_left (b + 9) hl) hl
  omega

def supportEqualTimed (eq : α → α → Bool × Nat) (H K : List α) : Bool × Nat :=
  let h := ListSupports.subsetTimed eq H K
  let k := ListSupports.subsetTimed eq K H
  (h.1 && k.1, h.2 + k.2 + 3)

theorem supportEqualTimed_correct [DecidableEq β] (eq : α → α → Bool × Nat)
    (e : α → β) (he : ∀ x y, (eq x y).1 = true ↔ e x = e y) (H K : List α) :
    (supportEqualTimed eq H K).1 = true ↔ ListSupports.erase e H = ListSupports.erase e K := by
  simp only [supportEqualTimed, Bool.and_eq_true, ListSupports.subsetTimed_correct eq e he]
  constructor
  · intro h
    exact Finset.Subset.antisymm h.1 h.2
  · intro h
    rw [h]
    exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩

theorem supportEqualTimed_small_bound (eq : α → α → Bool × Nat) (b : Nat)
    (hb : ∀ x y, (eq x y).2 ≤ b) (H K : List α)
    (hH : H.length ≤ 2) (hK : K.length ≤ 2) :
    (supportEqualTimed eq H K).2 ≤ 45 + 8 * b := by
  have h := ListSupports.subsetTimed_small_bound eq b hb H K hH hK
  have k := ListSupports.subsetTimed_small_bound eq b hb K H hK hH
  change _ + _ + 3 ≤ _
  omega

theorem traverseTimed_uniform_bound (f : α → β × Nat) (b : Nat) (xs : List α)
    (hb : ∀ x ∈ xs, (f x).2 ≤ b) :
    (traverseTimed f xs).2 ≤ 1 + (b + 3) * xs.length := by
  induction xs with
  | nil => simp [traverseTimed]
  | cons x xs ih =>
      have hx := hb x (by simp)
      have ht := ih (fun y hy => hb y (by simp [hy]))
      simp only [traverseTimed, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

theorem flatMap_length_bound (f : α → List β) (xs : List α) (b : Nat)
    (hb : ∀ x ∈ xs, (f x).length ≤ b) :
    (xs.flatMap f).length ≤ b * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx := hb x (by simp)
      have ht := ih (fun y hy => hb y (by simp [hy]))
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        Nat.mul_add, Nat.mul_one]
      omega

end Path2.CountedUnique
