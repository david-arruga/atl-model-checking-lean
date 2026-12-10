import Path2.CoalitionListViews
import Path2.CoalitionCache

/-! Build ordinary move-function lists once from the actual concrete cache.
Preparation enumerates masks, reads each actual stored list and constructs its
views. Queries return stored lists, without mapping or copying their elements.
The concrete source cache is retained alongside the view array. -/
namespace Path2.CoalitionViewCache
open MixedRadix CoalitionProfile CoalitionEnumeration CoalitionIndex

variable {a : Nat}

abbrev Entry (r : Radices a) := Σ m : Mask a, List (CoalitionListViews.Move r m)

/-- Specification only. Preparation uses the actual cache query's returned list. -/
def values (m : Prices) (r : Radices a) (mask : Mask a) :
    List (CoalitionListViews.Move r mask) :=
  (movesTimed m r mask).1.map (CoalitionListViews.equiv r mask)

theorem values_rows (m : Prices) (r : Radices a) (mask : Mask a) :
    (values m r mask).Nodup ∧ (values m r mask).length = volume (shape r mask) ∧
      ∀ p, p ∈ values m r mask := by
  refine ⟨(movesTimed_nodup m r mask).map (CoalitionListViews.equiv r mask).injective, ?_, ?_⟩
  · simp only [values, List.length_map, movesTimed_length]
  · intro p
    exact List.mem_map.mpr ⟨(CoalitionListViews.equiv r mask).symm p,
      movesTimed_complete m r mask _, (CoalitionListViews.equiv r mask).apply_symm_apply p⟩

def rowTimed {m : Prices} {r : Radices a} (c : IndexedProgram.ArrayPrices)
    (subtract : Nat) (source : CoalitionCache.Table m r) (mask : Mask a) : Entry r × Nat :=
  let original := CoalitionCache.queryTimed c subtract source mask
  let views := CoalitionListViews.listTimed r mask original.1
  (⟨mask, views.1⟩, original.2 + views.2 + 2)

theorem rowTimed_value {m : Prices} {r : Radices a} (c : IndexedProgram.ArrayPrices)
    (subtract : Nat) (source : CoalitionCache.Table m r) (mask : Mask a) :
    (rowTimed c subtract source mask).1 = ⟨mask, values m r mask⟩ := by
  simp only [rowTimed, CoalitionListViews.listTimed_value, CoalitionCache.queryTimed_value, values]

theorem rowTimed_cost {m : Prices} {r : Radices a} (c : IndexedProgram.ArrayPrices)
    (subtract : Nat) (source : CoalitionCache.Table m r) (mask : Mask a) :
    (rowTimed c subtract source mask).2 =
      7 + (m.multiply + m.add + 4) * a + 2 * subtract + c.read +
        4 * volume (shape r mask) := by
  simp only [rowTimed, CoalitionListViews.listTimed_cost, CoalitionCache.queryTimed_cost,
    CoalitionCache.queryTimed_value, movesTimed_length]
  omega

def rowsTimed {m : Prices} {r : Radices a} (c : IndexedProgram.ArrayPrices)
    (subtract : Nat) (source : CoalitionCache.Table m r) : List (Mask a) → List (Entry r) × Nat
  | [] => ([], 1)
  | mask :: masks =>
      let head := rowTimed c subtract source mask
      let tail := rowsTimed c subtract source masks
      (head.1 :: tail.1, head.2 + tail.2 + 3)

theorem rowsTimed_value {m : Prices} {r : Radices a} (c : IndexedProgram.ArrayPrices)
    (subtract : Nat) (source : CoalitionCache.Table m r) (masks : List (Mask a)) :
    (rowsTimed c subtract source masks).1 = masks.map (fun mask => ⟨mask, values m r mask⟩) := by
  induction masks with
  | nil => rfl
  | cons mask masks ih => simp only [rowsTimed, rowTimed_value, ih, List.map_cons]

theorem rowsTimed_length {m : Prices} {r : Radices a} (c : IndexedProgram.ArrayPrices)
    (subtract : Nat) (source : CoalitionCache.Table m r) (masks : List (Mask a)) :
    (rowsTimed c subtract source masks).1.length = masks.length := by
  rw [rowsTimed_value, List.length_map]

theorem rowsTimed_unit_bound {r : Radices a} (source : CoalitionCache.Table unitPrices r)
    (h : Positive r) (masks : List (Mask a)) :
    (rowsTimed ⟨1, 1, 1⟩ 1 source masks).2 ≤
      1 + (13 + 6 * a + 4 * volume r) * masks.length := by
  induction masks with
  | nil => simp [rowsTimed]
  | cons mask masks ih =>
      have hv := Nat.mul_le_mul_left 4 (shape_volume_le r h mask)
      have hc := rowTimed_cost ⟨1, 1, 1⟩ 1 source mask
      change (rowTimed ⟨1, 1, 1⟩ 1 source mask).2 +
        (rowsTimed ⟨1, 1, 1⟩ 1 source masks).2 + 3 ≤ _
      simp only [unitPrices, List.length_cons] at hc ih ⊢
      ring_nf at hc ih hv ⊢
      omega

structure Table (m : Prices) (r : Radices a) where
  source : CoalitionCache.Table m r
  coalitions : List (ATLExecutable.CoalitionCode (Fin a))
  coalitions_ok : coalitions = coalitionCodes m a
  data : Array (Entry r)
  data_ok : data.toList = (masksTimed m a).1.map (fun mask => ⟨mask, values m r mask⟩)

theorem Table.size_eq {m : Prices} {r : Radices a} (t : Table m r) : t.data.size = 2 ^ a := by
  have h := congrArg List.length t.data_ok
  simpa only [Array.length_toList, List.length_map, masksTimed_length] using h


theorem Table.coalitions_rows {m : Prices} {r : Radices a} (t : Table m r) :
    t.coalitions.Nodup ∧ ∀ A, A ∈ t.coalitions := by
  rw [t.coalitions_ok]
  exact ⟨coalitionCodes_nodup m a, coalitionCodes_complete m⟩

def prepareTimed {m : Prices} {r : Radices a} (c : IndexedProgram.ArrayPrices)
    (subtract : Nat) (source : CoalitionCache.Table m r) : Table m r × Nat :=
  let masks := masksTimed m a
  let codes := CoalitionListViews.masksTimed masks.1
  let rows := rowsTimed c subtract source masks.1
  let arr := DenseInputTable.fillTimed c rows.1 (Array.mkEmpty source.data.size)
  (⟨source, codes.1, CoalitionListViews.masksTimed_value masks.1, arr.1, by
    have hh : arr.1.toList = rows.1 := by
      simpa [arr] using DenseInputTable.fillTimed_toList c rows.1 (Array.mkEmpty source.data.size)
    exact hh.trans (rowsTimed_value c subtract source masks.1)⟩,
    masks.2 + codes.2 + rows.2 + arr.2 + c.reserveCell * source.data.size + 3)

theorem prepareTimed_cost {m : Prices} {r : Radices a} (c : IndexedProgram.ArrayPrices)
    (subtract : Nat) (source : CoalitionCache.Table m r) :
    (prepareTimed c subtract source).2 =
      (masksTimed m a).2 + (rowsTimed c subtract source (masksTimed m a).1).2 +
        (c.reserveCell + c.push + 7) * 2 ^ a + 5 := by
  simp only [prepareTimed, CoalitionListViews.masksTimed_cost, DenseInputTable.fillTimed_cost, rowsTimed_length,
    masksTimed_length, source.size_eq]
  ring

theorem prepareTimed_unit_bound {r : Radices a} (source : CoalitionCache.Table unitPrices r)
    (h : Positive r) : (prepareTimed ⟨1, 1, 1⟩ 1 source).2 ≤
      11 + 7 * a + (30 + 12 * a) * 2 ^ a * volume r := by
  have hr := rowsTimed_unit_bound source h (masksTimed unitPrices a).1
  rw [masksTimed_length] at hr
  have hv := Nat.mul_le_mul_left ((26 + 12 * a) * 2 ^ a) (volume_pos r h)
  rw [prepareTimed_cost, masksTimed_cost]
  simp only [unitPrices] at hr ⊢
  ring_nf at hr hv ⊢
  omega

def key {m : Prices} {r : Radices a} (t : Table m r) (mask : Mask a) : Nat :=
  t.data.size - 1 - (maskKeyTimed m mask).1.val

theorem key_lt {m : Prices} {r : Radices a} (t : Table m r) (mask : Mask a) :
    key t mask < t.data.size := by
  have hk := (maskKeyTimed m mask).1.isLt
  simp only [key, t.size_eq]
  omega

def lookup {m : Prices} {r : Radices a} (t : Table m r) (mask : Mask a) : Entry r :=
  t.data[key t mask]'(key_lt t mask)

theorem lookup_mask {m : Prices} {r : Radices a} (t : Table m r) (mask : Mask a) :
    (lookup t mask).1 = mask := by
  have keys : t.data.toList.map Sigma.fst = (masksTimed m a).1 := by
    rw [t.data_ok, List.map_map]
    change (masksTimed m a).1.map id = _
    simp
  have ht := key_lt t mask
  have hk : key t mask < 2 ^ a := by simpa only [t.size_eq] using ht
  have hl : key t mask < (masksTimed m a).1.length := by rw [masksTimed_length]; exact hk
  have he := congrArg (fun xs : List (Mask a) => xs[key t mask]?) keys
  simp only [List.getElem?_map, Array.getElem?_toList,
    Array.getElem?_eq_getElem ht, List.getElem?_eq_getElem hl, Option.map_some] at he
  have hm : (lookup t mask).1 = (masksTimed m a).1[key t mask]'hl := Option.some.inj he
  apply encode_injective (binary a)
  apply Fin.ext
  have hi := masks_encoded_at m a (key t mask) hk
  have hb := (maskKeyTimed m mask).1.isLt
  have hv := maskKeyTimed_value m mask
  have hh := congrArg (fun x : Mask a => (encode (binary a) x).val) hm
  rw [hi] at hh
  simp only [key, t.size_eq] at hh
  omega

theorem lookup_spec {m : Prices} {r : Radices a} (t : Table m r) (mask : Mask a) :
    lookup t mask = ⟨mask, values m r mask⟩ := by
  have he : lookup t mask ∈ t.data.toList := Array.getElem_mem_toList (key_lt t mask)
  rw [t.data_ok] at he
  obtain ⟨k, hk, he⟩ := List.mem_map.mp he
  have hm : k = mask := (congrArg Sigma.fst he).trans (lookup_mask t mask)
  cases hm
  exact he.symm

private theorem entry_cast (r : Radices a) (e : Entry r) (mask : Mask a)
    (xs : List (CoalitionListViews.Move r mask)) (he : e = ⟨mask, xs⟩) (hm : e.1 = mask) :
    cast (congrArg (fun k => List (CoalitionListViews.Move r k)) hm) e.2 = xs := by
  cases he
  rfl

def queryTimed {m : Prices} {r : Radices a} (c : IndexedProgram.ArrayPrices)
    (subtract : Nat) (t : Table m r) (mask : Mask a) :
    List (CoalitionListViews.Move r mask) × Nat :=
  let i := maskKeyTimed m mask
  let row := t.data[t.data.size - 1 - i.1.val]'(key_lt t mask)
  (cast (congrArg (fun k => List (CoalitionListViews.Move r k)) (lookup_mask t mask)) row.2,
    i.2 + 2 * subtract + c.read + 3)

theorem queryTimed_value {m : Prices} {r : Radices a} (c : IndexedProgram.ArrayPrices)
    (subtract : Nat) (t : Table m r) (mask : Mask a) :
    (queryTimed c subtract t mask).1 = values m r mask := by
  exact entry_cast r (lookup t mask) mask _ (lookup_spec t mask) (lookup_mask t mask)

theorem queryTimed_cost {m : Prices} {r : Radices a} (c : IndexedProgram.ArrayPrices)
    (subtract : Nat) (t : Table m r) (mask : Mask a) :
    (queryTimed c subtract t mask).2 =
      4 + (m.multiply + m.add + 4) * a + 2 * subtract + c.read := by
  simp only [queryTimed, maskKeyTimed_cost]
  omega

theorem queryTimed_rows {m : Prices} {r : Radices a} (c : IndexedProgram.ArrayPrices)
    (subtract : Nat) (t : Table m r) (mask : Mask a) :
    (queryTimed c subtract t mask).1.Nodup ∧
    (queryTimed c subtract t mask).1.length = volume (shape r mask) ∧
    ∀ p, p ∈ (queryTimed c subtract t mask).1 := by
  rw [queryTimed_value]
  exact values_rows m r mask


private theorem list_cast {a : Nat} (d e : Fin a → Nat) (h : d = e) (mask : Mask a)
    (xs : List (Selected d (maskCode mask))) :
    cast (congrArg (fun x => List (Selected x (maskCode mask))) h) xs =
      xs.map (cast (congrArg (fun x => Selected x (maskCode mask)) h)) := by
  cases h
  change xs = xs.map id
  simp

theorem values_radices (m : Prices) (d : Fin a → Nat) (mask : Mask a) :
    cast (congrArg (fun x => List (Selected x (maskCode mask)))
      (CoalitionListViews.coordinate_radices d)) (values m (JointProfile.radices d) mask) =
      (movesTimed m (JointProfile.radices d) mask).1.map (moveEquiv d mask) := by
  rw [list_cast (CoalitionListViews.coordinate (JointProfile.radices d)) d
    (CoalitionListViews.coordinate_radices d) mask (values m (JointProfile.radices d) mask)]
  simp only [values, List.map_map]
  apply List.map_congr_left
  intro p hp
  exact CoalitionListViews.equiv_radices d mask p

theorem values_cast_radices (m : Prices) (r : Radices a) (d : Fin a → Nat)
    (h : r = JointProfile.radices d) (mask : Mask a) :
    cast (congrArg (fun x => List (Selected x (maskCode mask)))
      ((congrArg CoalitionListViews.coordinate h).trans (CoalitionListViews.coordinate_radices d)))
      (values m r mask) =
      (movesTimed m (JointProfile.radices d) mask).1.map (moveEquiv d mask) := by
  cases h
  exact values_radices m d mask

end Path2.CoalitionViewCache
