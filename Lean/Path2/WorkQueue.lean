import Path2.IndexedSolverData

/-! Append-only FIFO, with a cached read cursor and direct membership marks.
Each vertex is appended at most once. Logical list views and proof fields erase.
The array primitive prices remain explicit; allocator/word costs are separate. -/
namespace Path2.WorkQueue

open IndexedSolverData

structure Prices where
  initCell : Nat
  reserveCell : Nat
  read : Nat
  write : Nat
  push : Nat

def requestUnit (c : Prices) : Nat := c.read + c.write + c.push + 8
def popUnit (c : Prices) : Nat := c.read + 6

structure Queue (n : Nat) where
  marks : Degrees n
  items : Array (Fin n)
  cursor : Nat
  cursor_le : cursor ≤ items.size
  nodup : items.toList.Nodup
  marks_ok : ∀ i, degree marks i = 1 ↔ i ∈ items.toList

def done {n : Nat} (q : Queue n) : List (Fin n) := q.items.toList.take q.cursor

def emptyTimed (c : Prices) (n : Nat) : Queue n × Nat :=
  (⟨zero n, Array.mkEmpty n, 0, by simp, by simp,
      by intro i; simp [degree_zero]⟩, 3 + (c.initCell + c.reserveCell) * n)

theorem emptyTimed_done (c : Prices) (n : Nat) : done (emptyTimed c n).1 = [] := rfl

theorem emptyTimed_cost (c : Prices) (n : Nat) :
    (emptyTimed c n).2 = 3 + (c.initCell + c.reserveCell) * n := rfl

def requestTimed {n : Nat} (c : Prices) (q : Queue n) (i : Fin n) : Queue n × Nat :=
  if h : degree q.marks i = 1 then (q, c.read + 3)
  else
    (⟨setDegree q.marks i 1, q.items.push i, q.cursor,
        by simpa only [Array.size_push] using q.cursor_le.trans (Nat.le_succ _),
        by
          have hi : i ∉ q.items.toList := fun hm => h ((q.marks_ok i).mpr hm)
          simpa [Array.toList_push] using q.nodup.concat hi,
        by
          intro j
          rw [degree_set]
          by_cases he : i = j
          · subst j; simp
          · simpa [he, Ne.symm he] using q.marks_ok j⟩,
      requestUnit c)

theorem requestTimed_cursor {n : Nat} (c : Prices) (q : Queue n) (i : Fin n) :
    (requestTimed c q i).1.cursor = q.cursor := by unfold requestTimed; split <;> rfl

theorem requestTimed_mem {n : Nat} (c : Prices) (q : Queue n) (i j : Fin n) :
    j ∈ (requestTimed c q i).1.items.toList ↔ j = i ∨ j ∈ q.items.toList := by
  unfold requestTimed
  split
  · rename_i h
    have hi := (q.marks_ok i).mp h
    constructor
    · exact Or.inr
    · rintro (rfl | hm) <;> assumption
  · simp [or_comm]

theorem requestTimed_done {n : Nat} (c : Prices) (q : Queue n) (i : Fin n) :
    done (requestTimed c q i).1 = done q := by
  unfold requestTimed
  split
  · rfl
  · simp [done, List.take_append, Nat.sub_eq_zero_of_le q.cursor_le]

theorem requestTimed_cost {n : Nat} (c : Prices) (q : Queue n) (i : Fin n) :
    (requestTimed c q i).2 ≤ requestUnit c := by
  unfold requestTimed
  split <;> simp only [requestUnit] <;> omega

theorem size_le {n : Nat} (q : Queue n) : q.items.size ≤ n := by
  simpa using q.nodup.length_le_card

theorem cursor_le {n : Nat} (q : Queue n) : q.cursor ≤ n := q.cursor_le.trans (size_le q)

def advance {n : Nat} (q : Queue n) (h : q.cursor < q.items.size) : Queue n :=
  { q with cursor := q.cursor + 1, cursor_le := by omega }

def popTimed {n : Nat} (c : Prices) (q : Queue n) : (Option (Fin n) × Queue n) × Nat :=
  if h : q.cursor < q.items.size then
    ((some q.items[q.cursor], advance q h), popUnit c)
  else ((none, q), 3)

theorem take_succ_lookup {X : Type} (xs : List X) (k : Nat) (hk : k < xs.length) :
    xs.take (k + 1) = xs.take k ++ [xs[k]] := by
  induction k generalizing xs with
  | zero => cases xs with
    | nil => simp at hk
    | cons x xs => rfl
  | succ k ih => cases xs with
    | nil => simp at hk
    | cons x xs =>
        have ht : k < xs.length := by simpa using hk
        change x :: xs.take (k + 1) = x :: (xs.take k ++ [xs[k]])
        rw [ih xs ht]

theorem lookup_not_mem_take {X : Type} (xs : List X) (hn : xs.Nodup)
    (k : Nat) (hk : k < xs.length) : xs[k] ∉ xs.take k := by
  induction k generalizing xs with
  | zero => simp
  | succ k ih => cases xs with
    | nil => simp at hk
    | cons x xs =>
        have ht : k < xs.length := by simpa using hk
        obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
        change xs[k] ∉ x :: xs.take k
        intro hm
        rcases List.mem_cons.mp hm with he | he
        · exact hx (he ▸ List.getElem_mem ht)
        · exact ih xs hxs ht he

theorem popTimed_none_iff {n : Nat} (c : Prices) (q : Queue n) :
    (popTimed c q).1.1 = none ↔ q.cursor = q.items.size := by
  unfold popTimed
  split <;> simp_all only [Option.some_ne_none, false_iff, true_iff] <;>
    have h := q.cursor_le <;> omega

theorem popTimed_some {n : Nat} (c : Prices) (q : Queue n) (i : Fin n)
    (h : (popTimed c q).1.1 = some i) :
    done (popTimed c q).1.2 = done q ++ [i] ∧ i ∉ done q ∧
      (popTimed c q).1.2.cursor = q.cursor + 1 := by
  unfold popTimed at h ⊢
  split at h
  · rename_i hk
    have he : q.items[q.cursor] = i := Option.some.inj h
    simp only [dif_pos hk]
    have ht : q.cursor < q.items.toList.length := by simpa using hk
    refine ⟨?_, ?_, rfl⟩
    · simpa [done, advance, he] using take_succ_lookup q.items.toList q.cursor ht
    · simpa [done, he] using lookup_not_mem_take q.items.toList q.nodup q.cursor ht
  · simp at h

theorem popTimed_cost {n : Nat} (c : Prices) (q : Queue n) :
    (popTimed c q).2 ≤ popUnit c := by
  unfold popTimed
  split <;> simp only [popUnit] <;> omega

theorem popTimed_none_queue {n : Nat} (c : Prices) (q : Queue n)
    (h : (popTimed c q).1.1 = none) : (popTimed c q).1.2 = q := by
  unfold popTimed at h ⊢
  split at h
  · simp at h
  · rename_i hn; simp only [dif_neg hn]

end Path2.WorkQueue
