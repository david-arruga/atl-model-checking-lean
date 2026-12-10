import Path2.TransitionRow
import Mathlib.Tactic.Ring

/-!
Explicit state-ordered transition input and its prepared array of row descriptors.
Each descriptor retains the concrete radix tuple and actual successor array.
Raw lists and profile casts occur only in specifications/types/proof fields after
preparation. Query execution fetches one descriptor and indexes its stored row.
The source counters retain arithmetic/array prices and agent-count dependence.
-/
namespace Path2.TransitionDirectory
open MixedRadix

structure Row (X : Type) (a : Nat) where
  shape : Radices a
  cells : List X
  length_ok : cells.length = volume shape

variable {X : Type} {a n : Nat}

theorem row_ext {r t : Row X a} (hs : r.shape = t.shape) (hc : r.cells = t.cells) :
    r = t := by
  cases r
  cases t
  cases hs
  cases hc
  rfl

def Row.asRaw (r : Row X a) : TransitionRow.Raw X r.shape :=
  ⟨r.cells, r.length_ok⟩

def Row.read (r : Row X a) (p : Profile r.shape) : X := r.asRaw.read p

theorem read_cast {r t : Row X a} (h : r = t) (p : Profile t.shape) :
    r.read (cast (congrArg Profile (congrArg Row.shape h).symm) p) = t.read p := by
  cases h
  rfl

structure Entry (X : Type) (a : Nat) where
  shape : Radices a
  data : Array X
  size_ok : data.size = volume shape

/-- Proof-only snapshot of a prepared descriptor; queries do not call it. -/
def Entry.snapshot (e : Entry X a) : Row X a :=
  ⟨e.shape, e.data.toList, by simpa only [Array.length_toList] using e.size_ok⟩

def prepareEntryTimed (m : Prices) (c : IndexedProgram.ArrayPrices) (r : Row X a) :
    Entry X a × Nat :=
  let t := TransitionRow.prepareTimed m c r.asRaw
  (⟨r.shape, t.1.data, t.1.size_eq⟩, t.2 + 1)

theorem prepareEntryTimed_snapshot (m : Prices) (c : IndexedProgram.ArrayPrices)
    (r : Row X a) : (prepareEntryTimed m c r).1.snapshot = r := by
  apply row_ext
  · rfl
  · exact TransitionRow.prepareTimed_cells m c r.asRaw

theorem prepareEntryTimed_cost (m : Prices) (c : IndexedProgram.ArrayPrices)
    (r : Row X a) :
    (prepareEntryTimed m c r).2 =
      5 + (m.multiply + 3) * a + (c.reserveCell + c.push + 3) * volume r.shape := by
  simp only [prepareEntryTimed, TransitionRow.prepareTimed_cost]
  omega

def mass (rows : List (Row X a)) : Nat :=
  (rows.map (fun r => volume r.shape)).sum

def fillTimed (m : Prices) (c : IndexedProgram.ArrayPrices) :
    List (Row X a) → Array (Entry X a) → Array (Entry X a) × Nat
  | [], acc => (acc, 1)
  | r :: rs, acc =>
      let row := prepareEntryTimed m c r
      let result := fillTimed m c rs (acc.push row.1)
      (result.1, row.2 + result.2 + c.push + 3)

theorem fillTimed_snapshot (m : Prices) (c : IndexedProgram.ArrayPrices)
    (rows : List (Row X a)) (acc : Array (Entry X a)) :
    (fillTimed m c rows acc).1.toList.map Entry.snapshot =
      acc.toList.map Entry.snapshot ++ rows := by
  induction rows generalizing acc with
  | nil => simp [fillTimed]
  | cons r rs ih =>
      simp [fillTimed, ih, prepareEntryTimed_snapshot, List.append_assoc]

theorem fillTimed_size (m : Prices) (c : IndexedProgram.ArrayPrices)
    (rows : List (Row X a)) (acc : Array (Entry X a)) :
    (fillTimed m c rows acc).1.size = acc.size + rows.length := by
  have h := congrArg List.length (fillTimed_snapshot m c rows acc)
  simpa only [List.length_map, Array.length_toList, List.length_append] using h

theorem fillTimed_cost (m : Prices) (c : IndexedProgram.ArrayPrices)
    (rows : List (Row X a)) (acc : Array (Entry X a)) :
    (fillTimed m c rows acc).2 =
      1 + (8 + c.push + (m.multiply + 3) * a) * rows.length +
        (c.reserveCell + c.push + 3) * mass rows := by
  induction rows generalizing acc with
  | nil => simp [fillTimed, mass]
  | cons r rs ih =>
      simp only [fillTimed, prepareEntryTimed_cost, ih, List.length_cons,
        mass, List.map_cons, List.sum_cons]
      ring

structure Raw (X : Type) (a n : Nat) where
  rows : List (Row X a)
  length_ok : rows.length = n

/-- Specification-only list lookup. The runtime directory uses an array. -/
def Raw.row (raw : Raw X a n) (s : Fin n) : Row X a :=
  raw.rows[s.val]'(by rw [raw.length_ok]; exact s.isLt)

theorem Raw.rows_eq_map (raw : Raw X a n) :
    raw.rows = (List.finRange n).map raw.row := by
  apply List.ext_getElem
  · simp [raw.length_ok]
  · intro i hi hj
    simp [Raw.row]

structure Table (raw : Raw X a n) where
  data : Array (Entry X a)
  data_ok : data.toList.map Entry.snapshot = raw.rows

theorem Table.size_eq {raw : Raw X a n} (t : Table raw) : t.data.size = n := by
  have h := congrArg List.length t.data_ok
  simpa only [List.length_map, Array.length_toList, raw.length_ok] using h

def prepareTimed (m : Prices) (c : IndexedProgram.ArrayPrices) (raw : Raw X a n) :
    Table raw × Nat :=
  let result := fillTimed m c raw.rows (Array.mkEmpty n)
  (⟨result.1, by simpa [result] using
      fillTimed_snapshot m c raw.rows (Array.mkEmpty n)⟩,
    result.2 + c.reserveCell * n + 2)

theorem prepareTimed_rows (m : Prices) (c : IndexedProgram.ArrayPrices)
    (raw : Raw X a n) :
    (prepareTimed m c raw).1.data.toList.map Entry.snapshot = raw.rows :=
  (prepareTimed m c raw).1.data_ok

theorem prepareTimed_cost (m : Prices) (c : IndexedProgram.ArrayPrices)
    (raw : Raw X a n) :
    (prepareTimed m c raw).2 =
      3 + (c.reserveCell + c.push + 8 + (m.multiply + 3) * a) * n +
        (c.reserveCell + c.push + 3) * mass raw.rows := by
  simp only [prepareTimed, fillTimed_cost, raw.length_ok]
  ring

def lookup {raw : Raw X a n} (t : Table raw) (s : Fin n) : Entry X a :=
  t.data[s.val]'(by rw [t.size_eq]; exact s.isLt)

theorem lookup_snapshot {raw : Raw X a n} (t : Table raw) (s : Fin n) :
    (lookup t s).snapshot = raw.row s := by
  have h := congrArg (fun xs : List (Row X a) => xs[s.val]?) t.data_ok
  have ht : s.val < t.data.size := by rw [t.size_eq]; exact s.isLt
  have hr : s.val < raw.rows.length := by rw [raw.length_ok]; exact s.isLt
  simp only [List.getElem?_map, Array.getElem?_toList,
    Array.getElem?_eq_getElem ht, List.getElem?_eq_getElem hr, Option.map_some] at h
  exact Option.some.inj h

def lookupTimed {raw : Raw X a n} (c : IndexedProgram.ArrayPrices)
    (t : Table raw) (s : Fin n) : Entry X a × Nat := (lookup t s, c.read + 2)

theorem lookupTimed_cost {raw : Raw X a n} (c : IndexedProgram.ArrayPrices)
    (t : Table raw) (s : Fin n) : (lookupTimed c t s).2 = c.read + 2 := rfl

def Entry.queryTimed (m : Prices) (c : IndexedProgram.ArrayPrices)
    (e : Entry X a) (p : Profile e.shape) : X × Nat :=
  let i := encodeTimed m e.shape p
  (e.data[i.1.val]'(by rw [e.size_ok]; exact i.1.isLt), i.2 + c.read + 2)

theorem Entry.queryTimed_value (m : Prices) (c : IndexedProgram.ArrayPrices)
    (e : Entry X a) (p : Profile e.shape) :
    (e.queryTimed m c p).1 = e.snapshot.read p :=
  TransitionRow.queryTimed_value m c
    (⟨e.data, rfl⟩ : TransitionRow.Table e.snapshot.asRaw) p

theorem Entry.queryTimed_cost (m : Prices) (c : IndexedProgram.ArrayPrices)
    (e : Entry X a) (p : Profile e.shape) :
    (e.queryTimed m c p).2 = 3 + (m.multiply + m.add + 4) * a + c.read := by
  simp only [Entry.queryTimed, encodeTimed_cost]
  omega

/-- The shape cast erases. Both runtime radix values and successors come from
one actual directory lookup; no raw-row list lookup is executed here. -/
def queryTimed {raw : Raw X a n} (m : Prices) (c : IndexedProgram.ArrayPrices)
    (t : Table raw) (s : Fin n) (p : Profile (raw.row s).shape) : X × Nat :=
  let row := lookupTimed c t s
  let shape_eq : (lookup t s).shape = (raw.row s).shape :=
    congrArg Row.shape (lookup_snapshot t s)
  let digits := cast (congrArg Profile shape_eq.symm) p
  let answer := row.1.queryTimed m c digits
  (answer.1, row.2 + answer.2 + 1)

theorem queryTimed_value {raw : Raw X a n} (m : Prices) (c : IndexedProgram.ArrayPrices)
    (t : Table raw) (s : Fin n) (p : Profile (raw.row s).shape) :
    (queryTimed m c t s p).1 = (raw.row s).read p := by
  exact (Entry.queryTimed_value m c (lookup t s) _).trans
    (read_cast (lookup_snapshot t s) p)

theorem queryTimed_cost {raw : Raw X a n} (m : Prices) (c : IndexedProgram.ArrayPrices)
    (t : Table raw) (s : Fin n) (p : Profile (raw.row s).shape) :
    (queryTimed m c t s p).2 = 6 + (m.multiply + m.add + 4) * a + 2 * c.read := by
  simp only [queryTimed, lookupTimed, Entry.queryTimed_cost]
  omega

def prepareQueryTimed (m : Prices) (c : IndexedProgram.ArrayPrices)
    (raw : Raw X a n) (s : Fin n) (p : Profile (raw.row s).shape) : X × Nat :=
  let table := prepareTimed m c raw
  let answer := queryTimed m c table.1 s p
  (answer.1, table.2 + answer.2 + 1)

theorem prepareQueryTimed_correct_cost (m : Prices) (c : IndexedProgram.ArrayPrices)
    (raw : Raw X a n) (s : Fin n) (p : Profile (raw.row s).shape) :
    (prepareQueryTimed m c raw s p).1 = (raw.row s).read p ∧
    (prepareQueryTimed m c raw s p).2 =
      10 + (c.reserveCell + c.push + 8 + (m.multiply + 3) * a) * n +
        (c.reserveCell + c.push + 3) * mass raw.rows +
        (m.multiply + m.add + 4) * a + 2 * c.read := by
  constructor
  · exact queryTimed_value m c _ s p
  · simp only [prepareQueryTimed, prepareTimed_cost, queryTimed_cost]
    omega

theorem prepareQueryTimed_unit_correct_cost (raw : Raw X a n) (s : Fin n)
    (p : Profile (raw.row s).shape) :
    (prepareQueryTimed unitPrices ⟨1, 1, 1⟩ raw s p).1 = (raw.row s).read p ∧
    (prepareQueryTimed unitPrices ⟨1, 1, 1⟩ raw s p).2 =
      12 + (10 + 4 * a) * n + 5 * mass raw.rows + 6 * a := by
  have h := prepareQueryTimed_correct_cost unitPrices ⟨1, 1, 1⟩ raw s p
  constructor
  · exact h.1
  · rw [h.2]
    simp only [unitPrices]
    ring

end Path2.TransitionDirectory
