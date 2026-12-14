import ATLWeakGames.CoalitionCache
import ATLWeakGames.TransitionDirectory

/-!
# Coalition caches by state

A traversal of the transition rows builds a cache from each state's action counts. A state
and a coalition mask then determine the move list.
-/
namespace ATLWeakGames.CoalitionDirectory
open MixedRadix CoalitionProfile

variable {X : Type} {a n : Nat}

structure Entry (m : Prices) (a : Nat) where
  shape : Radices a
  cache : CoalitionCache.Table m shape

def prepareEntryTimed (m : Prices) (c : IndexedProgram.ArrayPrices)
    (r : TransitionDirectory.Row X a) : Entry m a × Nat :=
  let cache := CoalitionCache.prepareTimed m c r.shape
  (⟨r.shape, cache.1⟩, cache.2 + 1)

theorem prepareEntryTimed_shape (m : Prices) (c : IndexedProgram.ArrayPrices)
    (r : TransitionDirectory.Row X a) : (prepareEntryTimed m c r).1.shape = r.shape := rfl

def fillTimed (m : Prices) (c : IndexedProgram.ArrayPrices) :
    List (TransitionDirectory.Row X a) → Array (Entry m a) → Array (Entry m a) × Nat
  | [], acc => (acc, 1)
  | r :: rs, acc =>
      let row := prepareEntryTimed m c r
      let tail := fillTimed m c rs (acc.push row.1)
      (tail.1, row.2 + tail.2 + c.push + 3)

theorem fillTimed_shapes (m : Prices) (c : IndexedProgram.ArrayPrices)
    (rows : List (TransitionDirectory.Row X a)) (acc : Array (Entry m a)) :
    (fillTimed m c rows acc).1.toList.map Entry.shape =
      acc.toList.map Entry.shape ++ rows.map TransitionDirectory.Row.shape := by
  induction rows generalizing acc with
  | nil => simp [fillTimed]
  | cons r rs ih =>
      simp [fillTimed, ih, prepareEntryTimed_shape, List.append_assoc]

/-- Specification only; the implementation does not recompute or sum costs. -/
def work (m : Prices) (c : IndexedProgram.ArrayPrices)
    (rows : List (TransitionDirectory.Row X a)) : Nat :=
  (rows.map (fun r => (CoalitionCache.prepareTimed m c r.shape).2)).sum

theorem fillTimed_cost (m : Prices) (c : IndexedProgram.ArrayPrices)
    (rows : List (TransitionDirectory.Row X a)) (acc : Array (Entry m a)) :
    (fillTimed m c rows acc).2 = 1 + (c.push + 4) * rows.length + work m c rows := by
  induction rows generalizing acc with
  | nil => simp [fillTimed, work]
  | cons r rs ih =>
      simp only [fillTimed, prepareEntryTimed, ih, work, List.length_cons,
        List.map_cons, List.sum_cons]
      ring

structure Table (m : Prices) (raw : TransitionDirectory.Raw X a n) where
  data : Array (Entry m a)
  data_ok : data.toList.map Entry.shape = raw.rows.map TransitionDirectory.Row.shape

theorem Table.size_eq {m : Prices} {raw : TransitionDirectory.Raw X a n}
    (t : Table m raw) : t.data.size = n := by
  calc
    t.data.size = t.data.toList.length := by rw [Array.length_toList]
    _ = (t.data.toList.map Entry.shape).length := by rw [List.length_map]
    _ = (raw.rows.map TransitionDirectory.Row.shape).length := congrArg List.length t.data_ok
    _ = raw.rows.length := by rw [List.length_map]
    _ = n := raw.length_ok

def prepareTimed (m : Prices) (c : IndexedProgram.ArrayPrices)
    (raw : TransitionDirectory.Raw X a n) : Table m raw × Nat :=
  let result := fillTimed m c raw.rows (Array.mkEmpty n)
  (⟨result.1, by simpa [result] using
    fillTimed_shapes m c raw.rows (Array.mkEmpty n)⟩,
    result.2 + c.reserveCell * n + 2)

theorem prepareTimed_shapes (m : Prices) (c : IndexedProgram.ArrayPrices)
    (raw : TransitionDirectory.Raw X a n) :
    (prepareTimed m c raw).1.data.toList.map Entry.shape =
      raw.rows.map TransitionDirectory.Row.shape := (prepareTimed m c raw).1.data_ok

theorem prepareTimed_cost (m : Prices) (c : IndexedProgram.ArrayPrices)
    (raw : TransitionDirectory.Raw X a n) :
    (prepareTimed m c raw).2 =
      3 + (c.reserveCell + c.push + 4) * n + work m c raw.rows := by
  simp only [prepareTimed, fillTimed_cost, raw.length_ok]
  ring

theorem work_unit_bound (rows : List (TransitionDirectory.Row X a))
    (h : ∀ r ∈ rows, Positive r.shape) :
    work unitPrices ⟨1, 1, 1⟩ rows ≤ (11 + 10 * a) * rows.length +
      (21 + 20 * a) * 2 ^ a * TransitionDirectory.mass rows := by
  induction rows with
  | nil => simp [work, TransitionDirectory.mass]
  | cons r rs ih =>
      have hp := CoalitionCache.prepareTimed_unit_bound r.shape (h r (by simp))
      have ht := ih (fun t ht => h t (by simp [ht]))
      simp only [work, TransitionDirectory.mass, List.map_cons,
        List.sum_cons, List.length_cons] at *
      ring_nf at hp ht ⊢
      omega

theorem prepareTimed_unit_bound (raw : TransitionDirectory.Raw X a n)
    (h : ∀ r ∈ raw.rows, Positive r.shape) :
    (prepareTimed unitPrices ⟨1, 1, 1⟩ raw).2 ≤
      3 + (17 + 10 * a) * n +
        (21 + 20 * a) * 2 ^ a * TransitionDirectory.mass raw.rows := by
  have hw := work_unit_bound raw.rows h
  rw [raw.length_ok] at hw
  rw [prepareTimed_cost]
  ring_nf at hw ⊢
  omega

def lookup {m : Prices} {raw : TransitionDirectory.Raw X a n}
    (t : Table m raw) (s : Fin n) : Entry m a :=
  t.data[s.val]'(by rw [t.size_eq]; exact s.isLt)

theorem lookup_shape {m : Prices} {raw : TransitionDirectory.Raw X a n}
    (t : Table m raw) (s : Fin n) : (lookup t s).shape = (raw.row s).shape := by
  have h := congrArg (fun xs : List (Radices a) => xs[s.val]?) t.data_ok
  have ht : s.val < t.data.size := by rw [t.size_eq]; exact s.isLt
  have hr : s.val < raw.rows.length := by rw [raw.length_ok]; exact s.isLt
  simp only [List.getElem?_map, Array.getElem?_toList,
    Array.getElem?_eq_getElem ht, List.getElem?_eq_getElem hr, Option.map_some] at h
  exact Option.some.inj h

def lookupTimed {m : Prices} {raw : TransitionDirectory.Raw X a n}
    (c : IndexedProgram.ArrayPrices) (t : Table m raw) (s : Fin n) : Entry m a × Nat :=
  (lookup t s, c.read + 2)

theorem lookupTimed_cost {m : Prices} {raw : TransitionDirectory.Raw X a n}
    (c : IndexedProgram.ArrayPrices) (t : Table m raw) (s : Fin n) :
    (lookupTimed c t s).2 = c.read + 2 := rfl

private theorem moves_cast (m : Prices) (r t : Radices a) (h : r = t) (mask : Mask a) :
    cast (congrArg (fun x => List (Profile (shape x mask))) h)
      (CoalitionEnumeration.movesTimed m r mask).1 =
      (CoalitionEnumeration.movesTimed m t mask).1 := by
  cases h
  rfl

def queryTimed {m : Prices} {raw : TransitionDirectory.Raw X a n}
    (c : IndexedProgram.ArrayPrices) (subtract : Nat) (t : Table m raw)
    (s : Fin n) (mask : Mask a) : List (Profile (shape (raw.row s).shape mask)) × Nat :=
  let row := lookupTimed c t s
  let answer := CoalitionCache.queryTimed c subtract row.1.cache mask
  let hs : (lookup t s).shape = (raw.row s).shape := lookup_shape t s
  (cast (congrArg (fun x => List (Profile (shape x mask))) hs) answer.1,
    row.2 + answer.2 + 1)

theorem queryTimed_value {m : Prices} {raw : TransitionDirectory.Raw X a n}
    (c : IndexedProgram.ArrayPrices) (subtract : Nat) (t : Table m raw)
    (s : Fin n) (mask : Mask a) :
    (queryTimed c subtract t s mask).1 =
      (CoalitionEnumeration.movesTimed m (raw.row s).shape mask).1 := by
  exact (congrArg
    (cast (congrArg (fun x => List (Profile (shape x mask))) (lookup_shape t s)))
    (CoalitionCache.queryTimed_value c subtract (lookup t s).cache mask)).trans
      (moves_cast m _ _ (lookup_shape t s) mask)

theorem queryTimed_cost {m : Prices} {raw : TransitionDirectory.Raw X a n}
    (c : IndexedProgram.ArrayPrices) (subtract : Nat) (t : Table m raw)
    (s : Fin n) (mask : Mask a) :
    (queryTimed c subtract t s mask).2 =
      7 + (m.multiply + m.add + 4) * a + 2 * subtract + 2 * c.read := by
  simp only [queryTimed, lookupTimed, CoalitionCache.queryTimed_cost]
  omega

theorem queryTimed_rows {m : Prices} {raw : TransitionDirectory.Raw X a n}
    (c : IndexedProgram.ArrayPrices) (subtract : Nat) (t : Table m raw)
    (s : Fin n) (mask : Mask a) :
    (queryTimed c subtract t s mask).1.Nodup ∧
    (queryTimed c subtract t s mask).1.length = volume (shape (raw.row s).shape mask) ∧
    ∀ p, p ∈ (queryTimed c subtract t s mask).1 := by
  rw [queryTimed_value]
  exact ⟨CoalitionEnumeration.movesTimed_nodup m _ mask,
    CoalitionEnumeration.movesTimed_length m _ mask,
    CoalitionEnumeration.movesTimed_complete m _ mask⟩

def prepareQueryTimed (m : Prices) (c : IndexedProgram.ArrayPrices) (subtract : Nat)
    (raw : TransitionDirectory.Raw X a n) (s : Fin n) (mask : Mask a) :
    List (Profile (shape (raw.row s).shape mask)) × Nat :=
  let table := prepareTimed m c raw
  let answer := queryTimed c subtract table.1 s mask
  (answer.1, table.2 + answer.2 + 1)

theorem prepareQueryTimed_unit_correct_bound (raw : TransitionDirectory.Raw X a n)
    (h : ∀ r ∈ raw.rows, Positive r.shape) (s : Fin n) (mask : Mask a) :
    (prepareQueryTimed unitPrices ⟨1, 1, 1⟩ 1 raw s mask).1 =
      (CoalitionEnumeration.movesTimed unitPrices (raw.row s).shape mask).1 ∧
    (prepareQueryTimed unitPrices ⟨1, 1, 1⟩ 1 raw s mask).2 ≤
      15 + (17 + 10 * a) * n +
        (21 + 20 * a) * 2 ^ a * TransitionDirectory.mass raw.rows + 6 * a := by
  have hp := prepareTimed_unit_bound raw h
  simp only [unitPrices] at hp
  constructor
  · exact queryTimed_value _ _ _ _ _
  · simp only [prepareQueryTimed, queryTimed_cost, unitPrices]
    omega

end ATLWeakGames.CoalitionDirectory
