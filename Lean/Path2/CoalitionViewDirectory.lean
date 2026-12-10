import Path2.CoalitionViewCache
import Path2.CoalitionDirectoryCGS

/-! State-ordered view caches from actual raw rows. Each concrete cache is built
once, then its actual lists are converted once. Original tuples and ordinary
function lists are both retained. CGS correspondence and casts are proof-only. -/
namespace Path2.CoalitionViewDirectory
open MixedRadix CoalitionProfile

variable {X : Type} {a n : Nat}

structure Entry (m : Prices) (a : Nat) where
  shape : Radices a
  cache : CoalitionViewCache.Table m shape

def prepareEntryTimed (m : Prices) (c : IndexedProgram.ArrayPrices) (subtract : Nat)
    (r : TransitionDirectory.Row X a) : Entry m a × Nat :=
  let source := CoalitionCache.prepareTimed m c r.shape
  let views := CoalitionViewCache.prepareTimed c subtract source.1
  (⟨r.shape, views.1⟩, source.2 + views.2 + 1)

def fillTimed (m : Prices) (c : IndexedProgram.ArrayPrices) (subtract : Nat) :
    List (TransitionDirectory.Row X a) → Array (Entry m a) → Array (Entry m a) × Nat
  | [], acc => (acc, 1)
  | r :: rs, acc =>
      let row := prepareEntryTimed m c subtract r
      let tail := fillTimed m c subtract rs (acc.push row.1)
      (tail.1, row.2 + tail.2 + c.push + 3)

theorem fillTimed_shapes (m : Prices) (c : IndexedProgram.ArrayPrices) (subtract : Nat)
    (rows : List (TransitionDirectory.Row X a)) (acc : Array (Entry m a)) :
    (fillTimed m c subtract rows acc).1.toList.map Entry.shape =
      acc.toList.map Entry.shape ++ rows.map TransitionDirectory.Row.shape := by
  induction rows generalizing acc with
  | nil => simp [fillTimed]
  | cons r rs ih => simp [fillTimed, ih, prepareEntryTimed, List.append_assoc]

/-- Specification only; runtime accumulates costs of the actual calls. -/
def work (m : Prices) (c : IndexedProgram.ArrayPrices) (subtract : Nat)
    (rows : List (TransitionDirectory.Row X a)) : Nat :=
  (rows.map (fun r =>
    let source := CoalitionCache.prepareTimed m c r.shape
    source.2 + (CoalitionViewCache.prepareTimed c subtract source.1).2)).sum

theorem fillTimed_cost (m : Prices) (c : IndexedProgram.ArrayPrices) (subtract : Nat)
    (rows : List (TransitionDirectory.Row X a)) (acc : Array (Entry m a)) :
    (fillTimed m c subtract rows acc).2 =
      1 + (c.push + 4) * rows.length + work m c subtract rows := by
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
  have h := congrArg List.length t.data_ok
  simpa only [List.length_map, Array.length_toList, raw.length_ok] using h

def prepareTimed (m : Prices) (c : IndexedProgram.ArrayPrices) (subtract : Nat)
    (raw : TransitionDirectory.Raw X a n) : Table m raw × Nat :=
  let result := fillTimed m c subtract raw.rows (Array.mkEmpty n)
  (⟨result.1, by simpa [result] using
    fillTimed_shapes m c subtract raw.rows (Array.mkEmpty n)⟩,
    result.2 + c.reserveCell * n + 2)

theorem prepareTimed_cost (m : Prices) (c : IndexedProgram.ArrayPrices) (subtract : Nat)
    (raw : TransitionDirectory.Raw X a n) :
    (prepareTimed m c subtract raw).2 =
      3 + (c.reserveCell + c.push + 4) * n + work m c subtract raw.rows := by
  simp only [prepareTimed, fillTimed_cost, raw.length_ok]
  ring

theorem work_unit_bound (rows : List (TransitionDirectory.Row X a))
    (h : ∀ r ∈ rows, Positive r.shape) :
    work unitPrices ⟨1, 1, 1⟩ 1 rows ≤ (22 + 17 * a) * rows.length +
      (51 + 32 * a) * 2 ^ a * TransitionDirectory.mass rows := by
  induction rows with
  | nil => simp [work, TransitionDirectory.mass]
  | cons r rs ih =>
      have hb := CoalitionCache.prepareTimed_unit_bound r.shape (h r (by simp))
      have hv := CoalitionViewCache.prepareTimed_unit_bound
        (CoalitionCache.prepareTimed unitPrices ⟨1, 1, 1⟩ r.shape).1 (h r (by simp))
      have ht := ih (fun t ht => h t (by simp [ht]))
      simp only [work, TransitionDirectory.mass, List.map_cons,
        List.sum_cons, List.length_cons] at *
      ring_nf at hb hv ht ⊢
      omega

theorem prepareTimed_unit_bound (raw : TransitionDirectory.Raw X a n)
    (h : ∀ r ∈ raw.rows, Positive r.shape) :
    (prepareTimed unitPrices ⟨1, 1, 1⟩ 1 raw).2 ≤
      3 + (28 + 17 * a) * n +
        (51 + 32 * a) * 2 ^ a * TransitionDirectory.mass raw.rows := by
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

private theorem values_cast (m : Prices) (r t : Radices a) (h : r = t) (mask : Mask a) :
    cast (congrArg (fun x => List (CoalitionListViews.Move x mask)) h)
      (CoalitionViewCache.values m r mask) = CoalitionViewCache.values m t mask := by
  cases h
  rfl

def queryTimed {m : Prices} {raw : TransitionDirectory.Raw X a n}
    (c : IndexedProgram.ArrayPrices) (subtract : Nat) (t : Table m raw)
    (s : Fin n) (mask : Mask a) : List (CoalitionListViews.Move (raw.row s).shape mask) × Nat :=
  let row := lookup t s
  let answer := CoalitionViewCache.queryTimed c subtract row.cache mask
  (cast (congrArg (fun x => List (CoalitionListViews.Move x mask)) (lookup_shape t s)) answer.1,
    c.read + 2 + answer.2 + 1)

theorem queryTimed_value {m : Prices} {raw : TransitionDirectory.Raw X a n}
    (c : IndexedProgram.ArrayPrices) (subtract : Nat) (t : Table m raw)
    (s : Fin n) (mask : Mask a) :
    (queryTimed c subtract t s mask).1 = CoalitionViewCache.values m (raw.row s).shape mask := by
  exact (congrArg
    (cast (congrArg (fun x => List (CoalitionListViews.Move x mask)) (lookup_shape t s)))
    (CoalitionViewCache.queryTimed_value c subtract (lookup t s).cache mask)).trans
      (values_cast m _ _ (lookup_shape t s) mask)

theorem queryTimed_cost {m : Prices} {raw : TransitionDirectory.Raw X a n}
    (c : IndexedProgram.ArrayPrices) (subtract : Nat) (t : Table m raw)
    (s : Fin n) (mask : Mask a) :
    (queryTimed c subtract t s mask).2 =
      7 + (m.multiply + m.add + 4) * a + 2 * subtract + 2 * c.read := by
  simp only [queryTimed, CoalitionViewCache.queryTimed_cost]
  omega

def coalitionsTimed {m : Prices} {raw : TransitionDirectory.Raw X a n}
    (c : IndexedProgram.ArrayPrices) (t : Table m raw) (s : Fin n) :
    List (ATLExecutable.CoalitionCode (Fin a)) × Nat :=
  let row := lookup t s
  (row.cache.coalitions, c.read + 3)

theorem coalitionsTimed_value {m : Prices} {raw : TransitionDirectory.Raw X a n}
    (c : IndexedProgram.ArrayPrices) (t : Table m raw) (s : Fin n) :
    (coalitionsTimed c t s).1 = CoalitionEnumeration.coalitionCodes m a :=
  (lookup t s).cache.coalitions_ok

theorem coalitionsTimed_cost {m : Prices} {raw : TransitionDirectory.Raw X a n}
    (c : IndexedProgram.ArrayPrices) (t : Table m raw) (s : Fin n) :
    (coalitionsTimed c t s).2 = c.read + 3 := rfl

end Path2.CoalitionViewDirectory

namespace Path2.CoalitionViewDirectoryCGS
open MixedRadix CoalitionProfile ATLExecutable ACGFiniteMoves ACGFiniteEnumeration
open ACGFiniteMoveVolume

variable {P : Type} {a n : Nat} (C : CGS P (Fin a) (Fin n))

def queryTimed {m : Prices} {raw : TransitionDirectory.Raw (Fin n) a n}
    (c : IndexedProgram.ArrayPrices) (subtract : Nat)
    (h : TransitionDirectoryCGS.Represents C raw) (t : CoalitionViewDirectory.Table m raw)
    (s : Fin n) (mask : Mask a) : List (CoalitionMoveCode C (maskCode mask) s) × Nat :=
  let answer := CoalitionViewDirectory.queryTimed c subtract t s mask
  let hd := (congrArg CoalitionListViews.coordinate (h.shape_eq s)).trans
    (CoalitionListViews.coordinate_radices (fun i => C.num_moves i s))
  (cast (congrArg (fun x => List (Selected x (maskCode mask))) hd) answer.1, answer.2 + 1)

theorem queryTimed_value {m : Prices} {raw : TransitionDirectory.Raw (Fin n) a n}
    (c : IndexedProgram.ArrayPrices) (subtract : Nat)
    (h : TransitionDirectoryCGS.Represents C raw) (t : CoalitionViewDirectory.Table m raw)
    (s : Fin n) (mask : Mask a) :
    (queryTimed C c subtract h t s mask).1 = CoalitionEnumeration.cgsMoves m C s mask := by
  let hd := (congrArg CoalitionListViews.coordinate (h.shape_eq s)).trans
    (CoalitionListViews.coordinate_radices (fun i => C.num_moves i s))
  exact (congrArg (cast (congrArg (fun x => List (Selected x (maskCode mask))) hd))
    (CoalitionViewDirectory.queryTimed_value c subtract t s mask)).trans
      (CoalitionViewCache.values_cast_radices m _ _ (h.shape_eq s) mask)

theorem queryTimed_rows {m : Prices} {raw : TransitionDirectory.Raw (Fin n) a n}
    (c : IndexedProgram.ArrayPrices) (subtract : Nat)
    (h : TransitionDirectoryCGS.Represents C raw) (t : CoalitionViewDirectory.Table m raw)
    (s : Fin n) (mask : Mask a) :
    (queryTimed C c subtract h t s mask).1.Nodup ∧
    (queryTimed C c subtract h t s mask).1.length = coalitionMoveCount C (maskCode mask) s ∧
    ∀ p, p ∈ (queryTimed C c subtract h t s mask).1 := by
  rw [queryTimed_value]
  exact ⟨CoalitionEnumeration.cgsMoves_nodup m C s mask,
    CoalitionEnumeration.cgsMoves_length m C s mask,
    CoalitionEnumeration.cgsMoves_complete m C s mask⟩

theorem queryTimed_cost {m : Prices} {raw : TransitionDirectory.Raw (Fin n) a n}
    (c : IndexedProgram.ArrayPrices) (subtract : Nat)
    (h : TransitionDirectoryCGS.Represents C raw) (t : CoalitionViewDirectory.Table m raw)
    (s : Fin n) (mask : Mask a) :
    (queryTimed C c subtract h t s mask).2 =
      8 + (m.multiply + m.add + 4) * a + 2 * subtract + 2 * c.read := by
  simp only [queryTimed, CoalitionViewDirectory.queryTimed_cost]
  omega

theorem prepareTimed_unit_linear {raw : TransitionDirectory.Raw (Fin n) a n}
    (h : TransitionDirectoryCGS.Represents C raw) (E : Listing C) :
    (CoalitionViewDirectory.prepareTimed unitPrices ⟨1, 1, 1⟩ 1 raw).2 ≤
      3 + (28 + 17 * a + (51 + 32 * a) * 2 ^ a) * moveVolume C E := by
  have hp := CoalitionViewDirectory.prepareTimed_unit_bound raw (CoalitionDirectoryCGS.rows_positive C h)
  have hn := TransitionDirectoryCGS.state_count_le_mass C h
  rw [TransitionDirectoryCGS.mass_eq_moveVolume C h E] at hp hn
  have hm := Nat.mul_le_mul_left (28 + 17 * a) hn
  ring_nf at hp hm ⊢
  omega

def prepareQueryTimed (m : Prices) (c : IndexedProgram.ArrayPrices) (subtract : Nat)
    {raw : TransitionDirectory.Raw (Fin n) a n} (h : TransitionDirectoryCGS.Represents C raw)
    (s : Fin n) (mask : Mask a) : List (CoalitionMoveCode C (maskCode mask) s) × Nat :=
  let table := CoalitionViewDirectory.prepareTimed m c subtract raw
  let answer := queryTimed C c subtract h table.1 s mask
  (answer.1, table.2 + answer.2 + 1)

theorem prepareQueryTimed_unit_correct_bound {raw : TransitionDirectory.Raw (Fin n) a n}
    (h : TransitionDirectoryCGS.Represents C raw) (E : Listing C) (s : Fin n) (mask : Mask a) :
    (prepareQueryTimed C unitPrices ⟨1, 1, 1⟩ 1 h s mask).1 =
      CoalitionEnumeration.cgsMoves unitPrices C s mask ∧
    (prepareQueryTimed C unitPrices ⟨1, 1, 1⟩ 1 h s mask).2 ≤
      16 + (28 + 17 * a + (51 + 32 * a) * 2 ^ a) * moveVolume C E + 6 * a := by
  have hp := prepareTimed_unit_linear C h E
  simp only [unitPrices] at hp
  constructor
  · exact queryTimed_value C ⟨1, 1, 1⟩ 1 h
      (CoalitionViewDirectory.prepareTimed unitPrices ⟨1, 1, 1⟩ 1 raw).1 s mask
  · simp only [prepareQueryTimed, queryTimed_cost, unitPrices]
    omega

end Path2.CoalitionViewDirectoryCGS
