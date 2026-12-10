import Path2.PreparedOrigin

/-!
Executable local deduplication. The quadratic generic bound is only applied
to compiler-local lists of length at most two or five, never to the global
vertex list. Equality prices are explicit, as are all filter traversals.
-/
namespace Path2.LocalUnique

open ACGFiniteListCost

def unique {X : Type} [DecidableEq X] : List X → List X
  | [] => []
  | x :: xs => x :: (unique xs).filter (fun y => decide (y ≠ x))

@[simp] theorem mem_unique {X : Type} [DecidableEq X] (x : X) (xs : List X) :
    x ∈ unique xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [unique]
  | cons y ys ih => simp [unique, ih]; tauto

theorem unique_nodup {X : Type} [DecidableEq X] (xs : List X) :
    (unique xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
      apply List.nodup_cons.mpr
      exact ⟨by simp, List.Pairwise.filter _ ih⟩

theorem unique_length_le {X : Type} [DecidableEq X] (xs : List X) :
    (unique xs).length ≤ xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hf := List.length_filter_le (fun y => decide (y ≠ x)) (unique xs)
      simp only [unique, List.length_cons]
      omega

def uniqueTimed {X : Type} [DecidableEq X] (equality : Nat) : List X → List X × Nat
  | [] => ([], 1)
  | x :: xs =>
      let r := uniqueTimed equality xs
      let f := filterTimed equality (fun y => decide (y ≠ x)) r.1
      (x :: f.1, r.2 + f.2 + 3)

theorem uniqueTimed_value {X : Type} [DecidableEq X] (k : Nat) (xs : List X) :
    (uniqueTimed k xs).1 = unique xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [uniqueTimed, unique, ih]

theorem uniqueTimed_bound {X : Type} [DecidableEq X] (k : Nat) (xs : List X) :
    (uniqueTimed k xs).2 ≤ 1 + (k + 8) * xs.length * xs.length := by
  induction xs with
  | nil => simp [uniqueTimed]
  | cons x xs ih =>
      have hl := Nat.mul_le_mul_left (k + 4) (unique_length_le xs)
      simp only [uniqueTimed, filterTimed_cost, uniqueTimed_value, List.length_cons]
      nlinarith

theorem uniqueTimed_bounded_length {X : Type} [DecidableEq X]
    (k n : Nat) (xs : List X) (h : xs.length ≤ n) :
    (uniqueTimed k xs).2 ≤ 1 + (k + 8) * n * n := by
  have hb := uniqueTimed_bound k xs
  have hm := Nat.mul_le_mul
    (Nat.mul_le_mul_left (k + 8) h) h
  omega

theorem nodup_map_of_injective {X Y : Type} (f : X → Y)
    (hf : Function.Injective f) (xs : List X) (hx : xs.Nodup) :
    (xs.map f).Nodup :=
  List.Pairwise.map f (fun _ _ h e => h (hf e)) hx

/-- Blocks can be concatenated without deduplication when their tags differ. -/
theorem nodup_flatMap_of_tag {X Y : Type} (xs : List X) (f : X → List Y)
    (tag : Y → Option X) (hx : xs.Nodup)
    (hn : ∀ x ∈ xs, (f x).Nodup)
    (ht : ∀ x ∈ xs, ∀ y ∈ f x, tag y = some x) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
      obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hx
      apply List.nodup_append.mpr
      refine ⟨hn x (by simp), ih htail
        (fun y hy => hn y (by simp [hy]))
        (fun y hy => ht y (by simp [hy])), ?_⟩
      intro u hu v hv huv
      obtain ⟨y, hy, hyv⟩ := List.mem_flatMap.mp hv
      have he : some x = some y :=
        (ht x (by simp) u hu).symm.trans
          ((congrArg tag huv).trans (ht y (by simp [hy]) v hyv))
      have hxy := Option.some.inj he
      exact hnot (hxy.symm ▸ hy)

end Path2.LocalUnique
