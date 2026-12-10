import Path2.IndexedProgram

/-!
A finite row-major input is supplied as a list of cells, not a lookup callback.
Preparation reserves one array and pushes every cell once in its input order.
The same returned table is used by direct row/column queries. The raw list is
observed only by the specification after preparation. Shape certificates erase.

Array prices are the existing abstract primitive prices. Arithmetic and fixed
record operations retain the source model; this is not a machine-cost theorem.
-/
namespace Path2.DenseInputTable

variable {X : Type} {n k : Nat}

structure Raw (X : Type) (n k : Nat) where
  cells : List X
  length_ok : cells.length = n * k

def key (s : Fin n) (a : Fin k) : Nat := s.val * k + a.val

theorem key_lt (s : Fin n) (a : Fin k) : key s a < n * k := by
  have hs := Nat.mul_le_mul_right k (Nat.succ_le_iff.mpr s.isLt)
  have ha := a.isLt
  simp only [Nat.succ_mul] at hs
  unfold key
  omega

/-- This list access specifies the input meaning; prepared queries do not call it. -/
def Raw.read (r : Raw X n k) (s : Fin n) (a : Fin k) : X :=
  r.cells[key s a]'(by rw [r.length_ok]; exact key_lt s a)

def fillTimed (c : IndexedProgram.ArrayPrices) : List X → Array X → Array X × Nat
  | [], acc => (acc, 1)
  | x :: xs, acc =>
      let r := fillTimed c xs (acc.push x)
      (r.1, r.2 + c.push + 3)

theorem fillTimed_toList (c : IndexedProgram.ArrayPrices) (xs : List X) (acc : Array X) :
    (fillTimed c xs acc).1.toList = acc.toList ++ xs := by
  induction xs generalizing acc with
  | nil => simp [fillTimed]
  | cons x xs ih => simp [fillTimed, ih, List.append_assoc]

theorem fillTimed_size (c : IndexedProgram.ArrayPrices) (xs : List X) (acc : Array X) :
    (fillTimed c xs acc).1.size = acc.size + xs.length := by
  have h := congrArg List.length (fillTimed_toList c xs acc)
  simpa using h

theorem fillTimed_cost (c : IndexedProgram.ArrayPrices) (xs : List X) (acc : Array X) :
    (fillTimed c xs acc).2 = 1 + (c.push + 3) * xs.length := by
  induction xs generalizing acc with
  | nil => simp [fillTimed]
  | cons x xs ih =>
      simp only [fillTimed, ih, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

structure Table (r : Raw X n k) where
  data : Array X
  data_ok : data.toList = r.cells

theorem Table.size_eq {r : Raw X n k} (t : Table r) : t.data.size = n * k := by
  have h := congrArg List.length t.data_ok
  simpa only [Array.length_toList, r.length_ok] using h

def prepareTimed (c : IndexedProgram.ArrayPrices) (r : Raw X n k) : Table r × Nat :=
  let result := fillTimed c r.cells (Array.mkEmpty (n * k))
  (⟨result.1, by simpa [result] using fillTimed_toList c r.cells (Array.mkEmpty (n * k))⟩,
    result.2 + c.reserveCell * (n * k) + 2)

theorem prepareTimed_cells (c : IndexedProgram.ArrayPrices) (r : Raw X n k) :
    (prepareTimed c r).1.data.toList = r.cells := (prepareTimed c r).1.data_ok

theorem prepareTimed_cost (c : IndexedProgram.ArrayPrices) (r : Raw X n k) :
    (prepareTimed c r).2 = 3 + (c.reserveCell + c.push + 3) * (n * k) := by
  simp only [prepareTimed, fillTimed_cost, r.length_ok, Nat.add_mul]
  omega

/-- One arithmetic key and one valid array access, without a default value. -/
def read {r : Raw X n k} (t : Table r) (s : Fin n) (a : Fin k) : X :=
  t.data[key s a]'(by rw [t.size_eq]; exact key_lt s a)

theorem read_eq {r : Raw X n k} (t : Table r) (s : Fin n) (a : Fin k) :
    read t s a = r.read s a := by
  have h := congrArg (fun xs : List X => xs[key s a]?) t.data_ok
  have ht : key s a < t.data.size := by rw [t.size_eq]; exact key_lt s a
  have hr : key s a < r.cells.length := by rw [r.length_ok]; exact key_lt s a
  simp only [Array.getElem?_toList, Array.getElem?_eq_getElem ht,
    List.getElem?_eq_getElem hr] at h
  exact Option.some.inj h

def queryTimed {r : Raw X n k} (c : IndexedProgram.ArrayPrices)
    (t : Table r) (s : Fin n) (a : Fin k) : X × Nat :=
  (read t s a, c.read + 3)

theorem queryTimed_value {r : Raw X n k} (c : IndexedProgram.ArrayPrices)
    (t : Table r) (s : Fin n) (a : Fin k) :
    (queryTimed c t s a).1 = r.read s a := read_eq t s a

theorem queryTimed_cost {r : Raw X n k} (c : IndexedProgram.ArrayPrices)
    (t : Table r) (s : Fin n) (a : Fin k) :
    (queryTimed c t s a).2 = c.read + 3 := rfl

theorem prepared_query_value (c : IndexedProgram.ArrayPrices)
    (r : Raw X n k) (s : Fin n) (a : Fin k) :
    (queryTimed c (prepareTimed c r).1 s a).1 = r.read s a :=
  queryTimed_value c _ s a

end Path2.DenseInputTable
