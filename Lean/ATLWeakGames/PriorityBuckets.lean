import ATLWeakGames.IndexedRowMass

/-!
# Grouping vertices by priority

One metadata lookup determines each vertex's bucket. The total number of entries is
independent of the number of empty levels.
-/
namespace ATLWeakGames.PriorityBuckets

open IndexedAdjacency

structure Prices where
  buckets : IndexedAdjacency.Prices
  colour : Nat

def fillUnit (c : Prices) : Nat := c.colour + edgeUnit c.buckets + 3

def TargetsBounded {B : Nat} (n : Nat) (d : Rows B) : Prop :=
  ∀ b v, v ∈ read d b → v < n

def fillTimed {n B : Nat} (c : Prices) (colour : Fin n → Fin B) :
    (k : Nat) → k ≤ n → Rows B × Nat
  | 0, _ => (empty B, 2 + c.buckets.initCell * B)
  | k + 1, hk =>
      let old := fillTimed c colour k (by omega)
      let i : Fin n := ⟨k, by omega⟩
      (push old.1 (colour i) i.val, old.2 + fillUnit c)

theorem fillTimed_cost {n B : Nat} (c : Prices) (colour : Fin n → Fin B)
    (k : Nat) (hk : k ≤ n) :
    (fillTimed c colour k hk).2 = 2 + c.buckets.initCell * B + fillUnit c * k := by
  induction k with
  | zero => simp [fillTimed]
  | succ k ih => simp only [fillTimed, ih]; ring

theorem fillTimed_bounded {n B : Nat} (c : Prices) (colour : Fin n → Fin B)
    (k : Nat) (hk : k ≤ n) : TargetsBounded n (fillTimed c colour k hk).1 := by
  induction k with
  | zero => intro b v hv; simp [fillTimed, read_empty] at hv
  | succ k ih =>
      intro b v hv
      rcases (mem_push _ _ _ _ _).mp hv with hnew | hold
      · have he : v = k := hnew.2
        omega
      · exact ih (by omega) b v hold

theorem fillTimed_mass {n B : Nat} (c : Prices) (colour : Fin n → Fin B)
    (k : Nat) (hk : k ≤ n) : IndexedRowMass.mass (fillTimed c colour k hk).1 = k := by
  induction k with
  | zero => exact IndexedRowMass.mass_empty B
  | succ k ih => simp only [fillTimed, IndexedRowMass.mass_push, ih]

theorem fillTimed_mem {n B : Nat} (c : Prices) (colour : Fin n → Fin B)
    (k : Nat) (hk : k ≤ n) (b : Fin B) (i : Fin n) :
    i.val ∈ read (fillTimed c colour k hk).1 b ↔ i.val < k ∧ colour i = b := by
  induction k with
  | zero => simp [fillTimed, read_empty]
  | succ k ih =>
      change i.val ∈ read (push (fillTimed c colour k (by omega)).1 (colour ⟨k, by omega⟩) k) b ↔ _
      rw [mem_push, ih]
      constructor
      · rintro (⟨hb, hi⟩ | ⟨hi, hb⟩)
        · have he : i = (⟨k, by omega⟩ : Fin n) := Fin.ext hi
          exact ⟨by omega, (congrArg colour he).trans hb⟩
        · exact ⟨by omega, hb⟩
      · rintro ⟨hi, hb⟩
        by_cases he : i.val = k
        · have hf : i = (⟨k, by omega⟩ : Fin n) := Fin.ext he
          exact Or.inl ⟨by simpa only [← hf] using hb, he⟩
        · exact Or.inr ⟨by omega, hb⟩

theorem fillTimed_full_mem {n B : Nat} (c : Prices) (colour : Fin n → Fin B)
    (b : Fin B) (i : Fin n) :
    i.val ∈ read (fillTimed c colour n (Nat.le_refl n)).1 b ↔ colour i = b := by
  simp only [fillTimed_mem, i.isLt, true_and]

end ATLWeakGames.PriorityBuckets
