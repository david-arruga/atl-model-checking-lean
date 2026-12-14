import ATLWeakGames.PriorityBuckets
import ATLWeakGames.PersistentAttractor

/-!
# A descending schedule of seeds

Traversing the priority buckets in descending order puts each vertex in exactly one seed
list. Empty levels contribute to the schedule length.
-/
namespace ATLWeakGames.PrioritySchedule

open IndexedAdjacency PriorityBuckets

def liftTimed {n : Nat} : (xs : List Nat) → (∀ v ∈ xs, v < n) → List (Fin n) × Nat
  | [], _ => ([], 1)
  | v :: xs, h =>
      let r := liftTimed xs (fun a ha => h a (by simp [ha]))
      (⟨v, h v (by simp)⟩ :: r.1, r.2 + 3)

theorem liftTimed_length {n : Nat} (xs : List Nat) (h : ∀ v ∈ xs, v < n) :
    (liftTimed xs h).1.length = xs.length := by
  induction xs with
  | nil => rfl
  | cons v xs ih => simp only [liftTimed, List.length_cons, ih]

theorem liftTimed_mem {n : Nat} (xs : List Nat) (h : ∀ v ∈ xs, v < n) (i : Fin n) :
    i ∈ (liftTimed xs h).1 ↔ i.val ∈ xs := by
  induction xs with
  | nil => simp [liftTimed]
  | cons v xs ih => simp [liftTimed, ih, Fin.ext_iff]

theorem liftTimed_cost {n : Nat} (xs : List Nat) (h : ∀ v ∈ xs, v < n) :
    (liftTimed xs h).2 = 1 + 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons v xs ih => simp only [liftTimed, ih, List.length_cons]; omega

def Ordered {n : Nat} (colour : Fin n → Nat) : Nat → List (Bool × List (Fin n)) → Prop
  | 0, [] => True
  | k + 1, q :: qs =>
      q.1 = decide (k % 2 = 0) ∧ (∀ i, i ∈ q.2 ↔ colour i = k) ∧ Ordered colour k qs
  | _, _ => False

def collectTimed {n B : Nat} (c : PriorityBuckets.Prices) (d : Rows B)
    (hd : TargetsBounded n d) : (k : Nat) → k ≤ B → List (Bool × List (Fin n)) × Nat
  | 0, _ => ([], 1)
  | k + 1, hk =>
      let b : Fin B := ⟨k, by omega⟩
      let seeds := liftTimed (read d b) (hd b)
      let tail := collectTimed c d hd k (by omega)
      ((decide (k % 2 = 0), seeds.1) :: tail.1,
        seeds.2 + tail.2 + c.buckets.read + 7)

theorem collectTimed_length {n B : Nat} (c : PriorityBuckets.Prices) (d : Rows B)
    (hd : TargetsBounded n d) (k : Nat) (hk : k ≤ B) :
    (collectTimed c d hd k hk).1.length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [collectTimed, List.length_cons, ih]

theorem collectTimed_seedCount {n B : Nat} (c : PriorityBuckets.Prices) (d : Rows B)
    (hd : TargetsBounded n d) (k : Nat) (hk : k ≤ B) :
    PersistentAttractor.seedCount (collectTimed c d hd k hk).1 = IndexedRowMass.prefixMass d k := by
  induction k with
  | zero => simp [collectTimed, PersistentAttractor.seedCount, IndexedRowMass.prefix_zero]
  | succ k ih =>
      simp only [collectTimed, PersistentAttractor.seedCount, liftTimed_length, ih,
        IndexedRowMass.prefix_succ d k (by omega)]
      omega

theorem collectTimed_cost {n B : Nat} (c : PriorityBuckets.Prices) (d : Rows B)
    (hd : TargetsBounded n d) (k : Nat) (hk : k ≤ B) :
    (collectTimed c d hd k hk).2 =
      1 + (c.buckets.read + 8) * k + 3 * IndexedRowMass.prefixMass d k := by
  induction k with
  | zero => simp [collectTimed, IndexedRowMass.prefix_zero]
  | succ k ih =>
      simp only [collectTimed, liftTimed_cost, ih, IndexedRowMass.prefix_succ d k (by omega)]
      ring

theorem collectTimed_ordered {n B : Nat} (c : PriorityBuckets.Prices) (d : Rows B)
    (hd : TargetsBounded n d) (colour : Fin n → Fin B)
    (hm : ∀ (b : Fin B) (i : Fin n), i.val ∈ read d b ↔ colour i = b) (k : Nat) (hk : k ≤ B) :
    Ordered (fun i => (colour i).val) k (collectTimed c d hd k hk).1 := by
  induction k with
  | zero => trivial
  | succ k ih =>
      refine ⟨rfl, ?_, ih (by omega)⟩
      intro i
      simp only [liftTimed_mem, hm, Fin.ext_iff]

def vertexUnit (c : PriorityBuckets.Prices) : Nat := fillUnit c + 3
def bucketUnit (c : PriorityBuckets.Prices) : Nat := c.buckets.initCell + c.buckets.read + 8

def prepareTimed {n B : Nat} (c : PriorityBuckets.Prices) (colour : Fin n → Fin B) :
    List (Bool × List (Fin n)) × Nat :=
  let d := fillTimed c colour n (Nat.le_refl n)
  let qs := collectTimed c d.1 (fillTimed_bounded c colour n (Nat.le_refl n)) B (Nat.le_refl B)
  (qs.1, d.2 + qs.2 + 1)

theorem prepareTimed_length {n B : Nat} (c : PriorityBuckets.Prices) (colour : Fin n → Fin B) :
    (prepareTimed c colour).1.length = B := collectTimed_length _ _ _ _ _

theorem prepareTimed_seedCount {n B : Nat} (c : PriorityBuckets.Prices) (colour : Fin n → Fin B) :
    PersistentAttractor.seedCount (prepareTimed c colour).1 = n := by
  simp only [prepareTimed, collectTimed_seedCount, IndexedRowMass.prefix_full, fillTimed_mass]

theorem prepareTimed_ordered {n B : Nat} (c : PriorityBuckets.Prices) (colour : Fin n → Fin B) :
    Ordered (fun i => (colour i).val) B (prepareTimed c colour).1 :=
  collectTimed_ordered c _ _ colour (fillTimed_full_mem c colour) B (Nat.le_refl B)

theorem prepareTimed_cost {n B : Nat} (c : PriorityBuckets.Prices) (colour : Fin n → Fin B) :
    (prepareTimed c colour).2 = 4 + bucketUnit c * B + vertexUnit c * n := by
  simp only [prepareTimed, fillTimed_cost, collectTimed_cost, IndexedRowMass.prefix_full,
    fillTimed_mass, bucketUnit, vertexUnit]
  ring

end ATLWeakGames.PrioritySchedule
