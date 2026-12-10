import Path2.PositionDirectory

/-! Actual outgoing adjacency arrays. One insertion per input pair reads the
source row, prepends its destination and writes the row back. Array allocation,
read and write prices are explicit source-operation charges; backend uniqueness,
copy-on-write and allocator costs are separate representation obligations.
The source-bound proofs erase; no runtime membership test or vertex search runs.
Rows keep reverse insertion order and may contain repeated destinations.
-/
namespace Path2.IndexedAdjacency

structure Prices where
  initCell : Nat
  read : Nat
  write : Nat

def edgeUnit (c : Prices) : Nat := c.read + c.write + 8

structure Rows (n : Nat) where
  data : Array (List Nat)
  size_ok : data.size = n

def empty (n : Nat) : Rows n :=
  ⟨Array.replicate n [], by simp⟩

def read {n : Nat} (d : Rows n) (i : Fin n) : List Nat :=
  d.data[i.val]'(by rw [d.size_ok]; exact i.isLt)

def push {n : Nat} (d : Rows n) (i : Fin n) (v : Nat) : Rows n :=
  ⟨d.data.set i.val (v :: read d i) (by rw [d.size_ok]; exact i.isLt), by simp [d.size_ok]⟩

theorem read_empty {n : Nat} (i : Fin n) : read (empty n) i = [] := by
  simp [read, empty]

theorem read_push {n : Nat} (d : Rows n) (i j : Fin n) (v : Nat) :
    read (push d i v) j = if i = j then v :: read d j else read d j := by
  by_cases h : i = j
  · subst j; simp [push, read]
  · have hn : i.val ≠ j.val := fun he => h (Fin.ext he)
    simp only [push, read, if_neg h]
    exact Array.getElem_set_ne (by rw [d.size_ok]; exact i.isLt)
      (by rw [d.size_ok]; exact j.isLt) hn

theorem mem_push {n : Nat} (d : Rows n) (i k : Fin n) (v j : Nat) :
    j ∈ read (push d i v) k ↔ (i = k ∧ j = v) ∨ j ∈ read d k := by
  rw [read_push]
  by_cases h : i = k <;> simp [h]

def Fits (n : Nat) (es : List (Nat × Nat)) : Prop :=
  ∀ e ∈ es, e.1 < n

def scanTimed {n : Nat} (c : Prices) :
    (d : Rows n) → (es : List (Nat × Nat)) → Fits n es → Rows n × Nat
  | d, [], _ => (d, 1)
  | d, e :: es, h =>
      let i : Fin n := ⟨e.1, h e (by simp)⟩
      let r := scanTimed c (push d i e.2) es (by
        intro a ha; exact h a (by simp [ha]))
      (r.1, r.2 + edgeUnit c)

theorem scanTimed_cost {n : Nat} (c : Prices) (d : Rows n)
    (es : List (Nat × Nat)) (h : Fits n es) :
    (scanTimed c d es h).2 = 1 + edgeUnit c * es.length := by
  induction es generalizing d with
  | nil => rfl
  | cons e es ih =>
      let i : Fin n := ⟨e.1, h e (by simp)⟩
      have ht : Fits n es := fun a ha => h a (by simp [ha])
      have hc := ih (push d i e.2) ht
      change (scanTimed c (push d i e.2) es ht).2 + edgeUnit c = _
      rw [hc, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

theorem scanTimed_mem {n : Nat} (c : Prices) (d : Rows n)
    (es : List (Nat × Nat)) (h : Fits n es) (i : Fin n) (j : Nat) :
    j ∈ read (scanTimed c d es h).1 i ↔ (i.val, j) ∈ es ∨ j ∈ read d i := by
  induction es generalizing d with
  | nil => simp [scanTimed]
  | cons e es ih =>
      obtain ⟨src, dst⟩ := e
      let k : Fin n := ⟨src, h (src, dst) (by simp)⟩
      have ht : Fits n es := fun a ha => h a (by simp [ha])
      change j ∈ read (scanTimed c (push d k dst) es ht).1 i ↔ _
      rw [ih, mem_push]
      have hp : (k = i ∧ j = dst) ↔ (i.val, j) = (src, dst) := by
        constructor
        · rintro ⟨hi, hj⟩
          have hv : src = i.val := congrArg Fin.val hi
          exact Prod.ext hv.symm hj
        · intro he
          have hi : i.val = src := congrArg Prod.fst he
          have hj : j = dst := congrArg Prod.snd he
          exact ⟨Fin.ext hi.symm, hj⟩
      rw [hp, List.mem_cons]
      constructor
      · rintro (ht | hh | hd)
        · exact Or.inl (Or.inr ht)
        · exact Or.inl (Or.inl hh)
        · exact Or.inr hd
      · rintro ((hh | ht) | hd)
        · exact Or.inr (Or.inl hh)
        · exact Or.inl ht
        · exact Or.inr (Or.inr hd)

def prepareTimed (c : Prices) (n : Nat) (es : List (Nat × Nat)) (h : Fits n es) :
    Rows n × Nat :=
  let r := scanTimed c (empty n) es h
  (r.1, 2 + c.initCell * n + r.2)

theorem prepareTimed_cost (c : Prices) (n : Nat) (es : List (Nat × Nat)) (h : Fits n es) :
    (prepareTimed c n es h).2 = 3 + c.initCell * n + edgeUnit c * es.length := by
  simp only [prepareTimed, scanTimed_cost]
  omega

theorem prepareTimed_mem (c : Prices) (n : Nat) (es : List (Nat × Nat)) (h : Fits n es)
    (i : Fin n) (j : Nat) :
    j ∈ read (prepareTimed c n es h).1 i ↔ (i.val, j) ∈ es := by
  simp only [prepareTimed, scanTimed_mem, read_empty, List.not_mem_nil, or_false]

theorem prepareTimed_targets_bounded (c : Prices) (n : Nat) (es : List (Nat × Nat))
    (h : Fits n es) (ht : ∀ e ∈ es, e.2 < n) (i : Fin n) (j : Nat)
    (hj : j ∈ read (prepareTimed c n es h).1 i) : j < n :=
  ht (i.val, j) ((prepareTimed_mem c n es h i j).mp hj)

def queryTimed {n : Nat} (c : Prices) (d : Rows n) (i : Fin n) : List Nat × Nat :=
  (read d i, c.read + 1)

theorem queryTimed_value {n : Nat} (c : Prices) (d : Rows n) (i : Fin n) :
    (queryTimed c d i).1 = read d i := rfl

theorem queryTimed_cost {n : Nat} (c : Prices) (d : Rows n) (i : Fin n) :
    (queryTimed c d i).2 = c.read + 1 := rfl

end Path2.IndexedAdjacency
