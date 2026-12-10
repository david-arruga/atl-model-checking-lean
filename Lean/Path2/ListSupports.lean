import ACGFiniteSupportPreparationCost

/-! Concrete list supports with fully counted equality callbacks. Internal
duplicates are permitted: erasure is a finite set, but executable scans never
construct that set. Outer candidate order and multiplicity are preserved.
Every equality, membership and subset traversal contributes its actual charge.
All scans are exhaustive; no uncharged semantic equality/subset oracle is used. -/
namespace Path2.ListSupports
open ACGFiniteListCost ACGFinitePreparationPrimitives ACGMinimalSupports

variable {α β : Type}

def erase [DecidableEq β] (e : α → β) (xs : List α) : Finset β :=
  (xs.map e).toFinset

theorem mem_erase [DecidableEq β] (e : α → β) (xs : List α) (y : β) :
    y ∈ erase e xs ↔ ∃ x ∈ xs, e x = y := by
  simp [erase]

theorem erase_append [DecidableEq β] (e : α → β) (xs ys : List α) :
    erase e (xs ++ ys) = erase e xs ∪ erase e ys := by
  simp [erase]

def allWithTimed (f : α → Bool × Nat) : List α → Bool × Nat
  | [] => (true, 1)
  | x :: xs =>
      let h := f x
      let t := allWithTimed f xs
      (h.1 && t.1, h.2 + t.2 + 3)

theorem allWithTimed_value (f : α → Bool × Nat) (xs : List α) :
    (allWithTimed f xs).1 = xs.all (fun x => (f x).1) := by
  induction xs <;> simp_all [allWithTimed]

theorem allWithTimed_bound (f : α → Bool × Nat) (b : Nat) (xs : List α)
    (h : ∀ x ∈ xs, (f x).2 ≤ b) :
    (allWithTimed f xs).2 ≤ 1 + (b + 3) * xs.length := by
  induction xs with
  | nil => simp [allWithTimed]
  | cons x xs ih =>
      have hx := h x (by simp)
      have ht := ih (fun y hy => h y (by simp [hy]))
      simp only [allWithTimed, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

def memberTimed (eq : α → α → Bool × Nat) (x : α) : List α → Bool × Nat
  | [] => (false, 1)
  | y :: ys =>
      let h := eq x y
      let t := memberTimed eq x ys
      (h.1 || t.1, h.2 + t.2 + 3)

theorem memberTimed_correct [DecidableEq β] (eq : α → α → Bool × Nat)
    (e : α → β) (he : ∀ x y, (eq x y).1 = true ↔ e x = e y)
    (x : α) (xs : List α) :
    (memberTimed eq x xs).1 = true ↔ e x ∈ erase e xs := by
  induction xs <;> simp_all [memberTimed, erase, he]

theorem memberTimed_bound (eq : α → α → Bool × Nat) (b : Nat)
    (hb : ∀ x y, (eq x y).2 ≤ b) (x : α) (xs : List α) :
    (memberTimed eq x xs).2 ≤ 1 + (b + 3) * xs.length := by
  induction xs with
  | nil => simp [memberTimed]
  | cons y ys ih =>
      have h := hb x y
      simp only [memberTimed, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

def subsetTimed (eq : α → α → Bool × Nat) (xs ys : List α) : Bool × Nat :=
  allWithTimed (fun x => memberTimed eq x ys) xs

theorem subsetTimed_correct [DecidableEq β] (eq : α → α → Bool × Nat)
    (e : α → β) (he : ∀ x y, (eq x y).1 = true ↔ e x = e y)
    (xs ys : List α) :
    (subsetTimed eq xs ys).1 = true ↔ erase e xs ⊆ erase e ys := by
  simp only [subsetTimed, allWithTimed_value, List.all_eq_true,
    memberTimed_correct eq e he]
  constructor
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := (mem_erase e xs y).mp hy
    exact h x hx
  · intro h x hx
    exact h ((mem_erase e xs (e x)).mpr ⟨x, hx, rfl⟩)

theorem subsetTimed_bound (eq : α → α → Bool × Nat) (b : Nat)
    (hb : ∀ x y, (eq x y).2 ≤ b) (xs ys : List α) :
    (subsetTimed eq xs ys).2 ≤ 1 + (4 + (b + 3) * ys.length) * xs.length := by
  calc
    (subsetTimed eq xs ys).2 ≤
        1 + (1 + (b + 3) * ys.length + 3) * xs.length :=
      allWithTimed_bound (fun x => memberTimed eq x ys)
        (1 + (b + 3) * ys.length) xs (fun x _ => memberTimed_bound eq b hb x ys)
    _ = 1 + (4 + (b + 3) * ys.length) * xs.length := by ring

theorem subsetTimed_small_bound (eq : α → α → Bool × Nat) (b : Nat)
    (hb : ∀ x y, (eq x y).2 ≤ b) (xs ys : List α)
    (hx : xs.length ≤ 2) (hy : ys.length ≤ 2) :
    (subsetTimed eq xs ys).2 ≤ 21 + 4 * b := by
  have h := subsetTimed_bound eq b hb xs ys
  have hy' := Nat.mul_le_mul_left (b + 3) hy
  have hx' := Nat.mul_le_mul_left (4 + (b + 3) * ys.length) hx
  nlinarith

def implicationTimed (eq : α → α → Bool × Nat) (H K : List α) : Bool × Nat :=
  let a := subsetTimed eq K H
  let b := subsetTimed eq H K
  (!a.1 || b.1, a.2 + b.2 + 2)

theorem implicationTimed_correct [DecidableEq β] (eq : α → α → Bool × Nat)
    (e : α → β) (he : ∀ x y, (eq x y).1 = true ↔ e x = e y)
    (H K : List α) : (implicationTimed eq H K).1 = true ↔
      (erase e K ⊆ erase e H → erase e H ⊆ erase e K) := by
  have hKH := subsetTimed_correct eq e he K H
  have hHK := subsetTimed_correct eq e he H K
  cases ha : (subsetTimed eq K H).1 <;>
    cases hb : (subsetTimed eq H K).1 <;>
    simp_all [implicationTimed]

def minimalTestTimed (eq : α → α → Bool × Nat)
    (xs : List (List α)) (H : List α) : Bool × Nat :=
  allWithTimed (implicationTimed eq H) xs

theorem minimalTestTimed_correct [DecidableEq β] (eq : α → α → Bool × Nat)
    (e : α → β) (he : ∀ x y, (eq x y).1 = true ↔ e x = e y)
    (xs : List (List α)) (H : List α) :
    (minimalTestTimed eq xs H).1 = true ↔
      ∀ K ∈ xs, erase e K ⊆ erase e H → erase e H ⊆ erase e K := by
  simp only [minimalTestTimed, allWithTimed_value, List.all_eq_true,
    implicationTimed_correct eq e he]

def pruneTimed (eq : α → α → Bool × Nat) (xs : List (List α)) :
    List (List α) × Nat :=
  filterWithTimed (minimalTestTimed eq xs) xs

theorem map_filter (f : α → β) (test : β → Bool) (xs : List α) :
    (xs.filter (fun x => test (f x))).map f = (xs.map f).filter test := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : test (f x) <;> simp [h, ih]

theorem pruneTimed_erasure [DecidableEq β] (eq : α → α → Bool × Nat)
    (e : α → β) (he : ∀ x y, (eq x y).1 = true ↔ e x = e y)
    (xs : List (List α)) :
    (pruneTimed eq xs).1.map (erase e) =
      (xs.map (erase e)).filter
        (fun H => decide (H ∈ prune (xs.map (erase e)).toFinset)) := by
  have hp : ∀ H ∈ xs, (minimalTestTimed eq xs H).1 =
      decide (erase e H ∈ prune (xs.map (erase e)).toFinset) := by
    intro H hH
    have hmem : erase e H ∈ (xs.map (erase e)).toFinset :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨H, hH, rfl⟩)
    have hspec : (minimalTestTimed eq xs H).1 = true ↔
        erase e H ∈ prune (xs.map (erase e)).toFinset := by
      rw [minimalTestTimed_correct eq e he]
      constructor
      · intro h
        apply Finset.mem_filter.mpr
        refine ⟨hmem, ?_⟩
        intro K hK
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hK)
        exact h k hk
      · intro h K hK
        have hk : erase e K ∈ (xs.map (erase e)).toFinset :=
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨K, hK, rfl⟩)
        exact (Finset.mem_filter.mp h).2 (erase e K) hk
    have hd : (decide (erase e H ∈ prune (xs.map (erase e)).toFinset) = true) ↔
        erase e H ∈ prune (xs.map (erase e)).toFinset := by
      rw [decide_eq_true_eq]
    apply Bool.eq_iff_iff.mpr
    exact hspec.trans hd.symm
  rw [pruneTimed, filterWithTimed_value]
  have hf := List.filter_congr hp
  rw [hf]
  exact map_filter (erase e)
    (fun H : Finset β => decide (H ∈ prune (xs.map (erase e)).toFinset)) xs

theorem pruneTimed_length (eq : α → α → Bool × Nat) (xs : List (List α)) :
    (pruneTimed eq xs).1.length ≤ xs.length := by
  simp only [pruneTimed, filterWithTimed_value]
  exact List.length_filter_le _ _

theorem pruneTimed_support_length (eq : α → α → Bool × Nat)
    (xs : List (List α)) (b : Nat) (h : ∀ H ∈ xs, H.length ≤ b) :
    ∀ H ∈ (pruneTimed eq xs).1, H.length ≤ b := by
  intro H hH
  rw [pruneTimed, filterWithTimed_value] at hH
  exact h H (List.mem_filter.mp hH).1

theorem pruneTimed_small_bound (eq : α → α → Bool × Nat) (b : Nat)
    (hb : ∀ x y, (eq x y).2 ≤ b) (xs : List (List α))
    (hn : xs.length ≤ 2) (hs : ∀ H ∈ xs, H.length ≤ 2) :
    (pruneTimed eq xs).2 ≤ 199 + 32 * b := by
  have hm : ∀ H ∈ xs, (minimalTestTimed eq xs H).2 ≤ 95 + 16 * b := by
    intro H hH
    have h := allWithTimed_bound (implicationTimed eq H) (44 + 8 * b) xs (by
      intro K hK
      have hKH := subsetTimed_small_bound eq b hb K H (hs K hK) (hs H hH)
      have hHK := subsetTimed_small_bound eq b hb H K (hs H hH) (hs K hK)
      change _ + _ + 2 ≤ _
      omega)
    have hn' := Nat.mul_le_mul_left (44 + 8 * b + 3) hn
    change (allWithTimed (implicationTimed eq H) xs).2 ≤ _
    nlinarith
  have h := filterWithTimed_bound (minimalTestTimed eq xs) (95 + 16 * b) xs hm
  have hn' := Nat.mul_le_mul_left (95 + 16 * b + 4) hn
  change (filterWithTimed (minimalTestTimed eq xs) xs).2 ≤ _
  nlinarith

end Path2.ListSupports
