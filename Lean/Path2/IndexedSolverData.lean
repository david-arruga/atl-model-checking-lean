import Path2.IndexedRowMass

/-! One scan of each outgoing row constructs predecessor occurrence lists and
caches its length. Every edge occurrence causes one predecessor insertion;
every vertex causes one degree write. Repeated edges are retained consistently.
The array mutation/allocation prices are explicit; backend costs stay separate.
This prepares solver data and does not decide a winning region. -/
namespace Path2.IndexedSolverData

open IndexedAdjacency

structure Degrees (n : Nat) where
  data : Array Nat
  size_ok : data.size = n

def zero (n : Nat) : Degrees n := ⟨Array.replicate n 0, by simp⟩

def degree {n : Nat} (d : Degrees n) (i : Fin n) : Nat :=
  d.data[i.val]'(by rw [d.size_ok]; exact i.isLt)

def setDegree {n : Nat} (d : Degrees n) (i : Fin n) (v : Nat) : Degrees n :=
  ⟨d.data.set i.val v (by rw [d.size_ok]; exact i.isLt), by simp [d.size_ok]⟩

theorem degree_zero {n : Nat} (i : Fin n) : degree (zero n) i = 0 := by
  simp [degree, zero]

theorem degree_set {n : Nat} (d : Degrees n) (i j : Fin n) (v : Nat) :
    degree (setDegree d i v) j = if i = j then v else degree d j := by
  by_cases h : i = j
  · subst j; simp [setDegree, degree]
  · have hn : i.val ≠ j.val := fun he => h (Fin.ext he)
    simp only [setDegree, degree, if_neg h]
    exact Array.getElem_set_ne (by rw [d.size_ok]; exact i.isLt)
      (by rw [d.size_ok]; exact j.isLt) hn

def Bounded {n : Nat} (d : Rows n) : Prop := ∀ i j, j ∈ read d i → j < n

structure RowResult (n : Nat) where
  rows : Rows n
  count : Nat
  work : Nat

def arcUnit (p : Prices) : Nat := edgeUnit p + 3
def rowUnit (p q : Prices) : Nat := p.read + q.write + 8
def vertexUnit (p q : Prices) : Nat := p.initCell + q.initCell + rowUnit p q

def rowTimed {n : Nat} (p : Prices) (src : Fin n) :
    (xs : List Nat) → (∀ j ∈ xs, j < n) → Rows n → RowResult n
  | [], _, d => ⟨d, 0, 1⟩
  | j :: xs, h, d =>
      let r := rowTimed p src xs (fun a ha => h a (by simp [ha]))
        (push d ⟨j, h j (by simp)⟩ src.val)
      ⟨r.rows, r.count + 1, r.work + arcUnit p⟩

theorem rowTimed_count {n : Nat} (p : Prices) (src : Fin n)
    (xs : List Nat) (h : ∀ j ∈ xs, j < n) (d : Rows n) :
    (rowTimed p src xs h d).count = xs.length := by
  induction xs generalizing d with
  | nil => rfl
  | cons j xs ih => simp only [rowTimed, ih, List.length_cons]

theorem rowTimed_cost {n : Nat} (p : Prices) (src : Fin n)
    (xs : List Nat) (h : ∀ j ∈ xs, j < n) (d : Rows n) :
    (rowTimed p src xs h d).work = 1 + arcUnit p * xs.length := by
  induction xs generalizing d with
  | nil => simp [rowTimed]
  | cons j xs ih =>
      simp only [rowTimed, ih, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

theorem rowTimed_multiplicity {n : Nat} (p : Prices) (src : Fin n)
    (xs : List Nat) (h : ∀ j ∈ xs, j < n) (d : Rows n) (i j : Fin n) :
    (read (rowTimed p src xs h d).rows j).count i.val =
      (if src = i then xs.count j.val else 0) + (read d j).count i.val := by
  induction xs generalizing d with
  | nil => simp [rowTimed]
  | cons v xs ih =>
      let k : Fin n := ⟨v, h v (by simp)⟩
      change (read (rowTimed p src xs _ (push d k src.val)).rows j).count i.val = _
      rw [ih, read_push]
      by_cases hs : src = i
      · subst src
        by_cases hj : k = j
        · have hv : v = j.val := congrArg Fin.val hj
          simp [hj, hv, List.count_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        · have hv : v ≠ j.val := fun he => hj (Fin.ext he)
          simp [hj, hv, Ne.symm hv, List.count_cons]
      · have hs' : src.val ≠ i.val := fun he => hs (Fin.ext he)
        by_cases hj : k = j <;> simp [hs, hs', Ne.symm hs', hj, List.count_cons]

theorem rowTimed_bounded {n : Nat} (p : Prices) (src : Fin n)
    (xs : List Nat) (h : ∀ j ∈ xs, j < n) (d : Rows n) (hd : Bounded d) :
    Bounded (rowTimed p src xs h d).rows := by
  induction xs generalizing d with
  | nil => exact hd
  | cons v xs ih =>
      apply ih
      intro i j hj
      rcases (mem_push _ _ _ _ _).mp hj with hnew | hold
      · simpa only [hnew.2] using src.isLt
      · exact hd i j hold

structure Data (n : Nat) where
  predecessors : Rows n
  degrees : Degrees n

def scanTimed {n : Nat} (p q : Prices) (d : Rows n) (hd : Bounded d) :
    (k : Nat) → k ≤ n → Data n × Nat
  | 0, _ => (⟨empty n, zero n⟩, 2 + (p.initCell + q.initCell) * n)
  | k + 1, hk =>
      let old := scanTimed p q d hd k (by omega)
      let i : Fin n := ⟨k, by omega⟩
      let r := rowTimed p i (read d i) (hd i) old.1.predecessors
      (⟨r.rows, setDegree old.1.degrees i r.count⟩,
        old.2 + r.work + p.read + q.write + 7)

theorem scanTimed_degree {n : Nat} (p q : Prices) (d : Rows n) (hd : Bounded d)
    (k : Nat) (hk : k ≤ n) (i : Fin n) :
    degree (scanTimed p q d hd k hk).1.degrees i =
      if i.val < k then (read d i).length else 0 := by
  induction k with
  | zero => simp [scanTimed, degree_zero]
  | succ k ih =>
      simp only [scanTimed, degree_set, rowTimed_count, ih]
      by_cases he : (⟨k, by omega⟩ : Fin n) = i
      · subst i; simp
      · have hn : k ≠ i.val := fun hval => he (Fin.ext hval)
        simp only [if_neg he]
        by_cases hi : i.val < k
        · simp [hi, show i.val < k + 1 by omega]
        · simp [hi, show ¬ i.val < k + 1 by omega]

theorem scanTimed_multiplicity {n : Nat} (p q : Prices) (d : Rows n) (hd : Bounded d)
    (k : Nat) (hk : k ≤ n) (i j : Fin n) :
    (read (scanTimed p q d hd k hk).1.predecessors j).count i.val =
      if i.val < k then (read d i).count j.val else 0 := by
  induction k with
  | zero => simp [scanTimed, read_empty]
  | succ k ih =>
      simp only [scanTimed, rowTimed_multiplicity, ih]
      by_cases he : (⟨k, by omega⟩ : Fin n) = i
      · subst i; simp
      · have hn : k ≠ i.val := fun hval => he (Fin.ext hval)
        simp only [if_neg he, Nat.zero_add]
        by_cases hi : i.val < k
        · simp [hi, show i.val < k + 1 by omega]
        · simp [hi, show ¬ i.val < k + 1 by omega]

theorem scanTimed_bounded {n : Nat} (p q : Prices) (d : Rows n) (hd : Bounded d)
    (k : Nat) (hk : k ≤ n) : Bounded (scanTimed p q d hd k hk).1.predecessors := by
  induction k with
  | zero => intro i j hj; simp [scanTimed, read_empty] at hj
  | succ k ih => exact rowTimed_bounded _ _ _ _ _ (ih (by omega))

theorem scanTimed_cost {n : Nat} (p q : Prices) (d : Rows n) (hd : Bounded d)
    (k : Nat) (hk : k ≤ n) :
    (scanTimed p q d hd k hk).2 = 2 + (p.initCell + q.initCell) * n +
      rowUnit p q * k + arcUnit p * IndexedRowMass.prefixMass d k := by
  induction k with
  | zero => simp [scanTimed, IndexedRowMass.prefix_zero]
  | succ k ih =>
      simp only [scanTimed, rowTimed_cost, ih, IndexedRowMass.prefix_succ d k (by omega), rowUnit]
      ring

def prepareTimed {n : Nat} (p q : Prices) (d : Rows n) (hd : Bounded d) : Data n × Nat :=
  scanTimed p q d hd n (Nat.le_refl n)

theorem prepareTimed_degree {n : Nat} (p q : Prices) (d : Rows n) (hd : Bounded d) (i : Fin n) :
    degree (prepareTimed p q d hd).1.degrees i = (read d i).length := by
  simp only [prepareTimed, scanTimed_degree, i.isLt, if_true]

theorem prepareTimed_multiplicity {n : Nat} (p q : Prices) (d : Rows n)
    (hd : Bounded d) (i j : Fin n) :
    (read (prepareTimed p q d hd).1.predecessors j).count i.val = (read d i).count j.val := by
  simp only [prepareTimed, scanTimed_multiplicity, i.isLt, if_true]

theorem prepareTimed_mem {n : Nat} (p q : Prices) (d : Rows n)
    (hd : Bounded d) (i j : Fin n) :
    i.val ∈ read (prepareTimed p q d hd).1.predecessors j ↔ j.val ∈ read d i := by
  rw [← List.count_pos_iff, prepareTimed_multiplicity, List.count_pos_iff]

theorem prepareTimed_bounded {n : Nat} (p q : Prices) (d : Rows n) (hd : Bounded d) :
    Bounded (prepareTimed p q d hd).1.predecessors := scanTimed_bounded _ _ _ _ _ _

theorem prepareTimed_cost {n : Nat} (p q : Prices) (d : Rows n) (hd : Bounded d) :
    (prepareTimed p q d hd).2 =
      2 + vertexUnit p q * n + arcUnit p * IndexedRowMass.mass d := by
  simp only [prepareTimed, scanTimed_cost, IndexedRowMass.prefix_full, vertexUnit]
  ring

def degreeTimed {n : Nat} (q : Prices) (d : Degrees n) (i : Fin n) : Nat × Nat :=
  (degree d i, q.read + 1)

theorem degreeTimed_cost {n : Nat} (q : Prices) (d : Degrees n) (i : Fin n) :
    (degreeTimed q d i).2 = q.read + 1 := rfl

end Path2.IndexedSolverData
