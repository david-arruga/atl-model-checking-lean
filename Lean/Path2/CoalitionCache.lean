import Path2.CoalitionIndex

/-! A prepared array of the actual coalition lists for one concrete radix tuple.
Only preparation enumerates moves. A query encodes the concrete binary mask,
reverses its index using the stored array size, and returns the stored list.
Dependent casts erase; subtraction has its own explicit primitive price. -/
namespace Path2.CoalitionCache
open MixedRadix CoalitionProfile CoalitionEnumeration CoalitionIndex

variable {a : Nat}

structure Table (m : Prices) (r : Radices a) where
  data : Array (CoalitionEnumeration.Entry r)
  data_ok : data.toList = (allTimed m r).1

theorem Table.size_eq {m : Prices} {r : Radices a} (t : Table m r) :
    t.data.size = 2 ^ a := by
  have h := congrArg List.length t.data_ok
  simpa only [Array.length_toList, allTimed_length] using h

def prepareTimed (m : Prices) (c : IndexedProgram.ArrayPrices) (r : Radices a) :
    Table m r × Nat :=
  let cap := capacityTimed m a
  let rows := allTimed m r
  let result := DenseInputTable.fillTimed c rows.1 (Array.mkEmpty cap.1)
  (⟨result.1, by simpa [result] using
    DenseInputTable.fillTimed_toList c rows.1 (Array.mkEmpty cap.1)⟩,
    cap.2 + rows.2 + result.2 + c.reserveCell * cap.1 + 2)

theorem prepareTimed_rows (m : Prices) (c : IndexedProgram.ArrayPrices) (r : Radices a) :
    (prepareTimed m c r).1.data.toList = (allTimed m r).1 :=
  (prepareTimed m c r).1.data_ok

theorem prepareTimed_cost (m : Prices) (c : IndexedProgram.ArrayPrices) (r : Radices a) :
    (prepareTimed m c r).2 = (allTimed m r).2 + 4 + (m.multiply + 2) * a +
      (c.reserveCell + c.push + 3) * 2 ^ a := by
  simp only [prepareTimed, capacityTimed_cost, capacityTimed_value,
    DenseInputTable.fillTimed_cost, allTimed_length]
  ring

theorem prepareTimed_unit_bound (r : Radices a) (h : Positive r) :
    (prepareTimed unitPrices ⟨1, 1, 1⟩ r).2 ≤
      11 + 10 * a + (21 + 20 * a) * 2 ^ a * volume r := by
  have hg := allTimed_unit_bound r h
  have hv := Nat.mul_le_mul_left (5 * 2 ^ a) (volume_pos r h)
  rw [prepareTimed_cost]
  simp only [unitPrices, Nat.mul_one] at *
  ring_nf at hg hv ⊢
  omega

/-- Specification of the direct reverse index; there is no list search. -/
def key {m : Prices} {r : Radices a} (t : Table m r) (mask : Mask a) : Nat :=
  t.data.size - 1 - (maskKeyTimed m mask).1.val

theorem key_lt {m : Prices} {r : Radices a} (t : Table m r) (mask : Mask a) :
    key t mask < t.data.size := by
  have hk := (maskKeyTimed m mask).1.isLt
  rw [t.size_eq]
  unfold key
  rw [t.size_eq]
  omega

def lookup {m : Prices} {r : Radices a} (t : Table m r) (mask : Mask a) :
    CoalitionEnumeration.Entry r := t.data[key t mask]'(key_lt t mask)

theorem lookup_mask {m : Prices} {r : Radices a} (t : Table m r) (mask : Mask a) :
    (lookup t mask).1 = mask := by
  have keys : t.data.toList.map Sigma.fst = (masksTimed m a).1 :=
    (congrArg (List.map Sigma.fst) t.data_ok).trans (allTimed_masks m r)
  have ht := key_lt t mask
  have hk : key t mask < 2 ^ a := by simpa only [t.size_eq] using ht
  have hl : key t mask < (masksTimed m a).1.length := by
    rw [masksTimed_length]; exact hk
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

private theorem entry_spec (m : Prices) (r : Radices a)
    (e : CoalitionEnumeration.Entry r) (he : e ∈ (allTimed m r).1) :
    e = ⟨e.1, (movesTimed m r e.1).1⟩ := by
  change e ∈ (generateTimed m r (masksTimed m a).1).1 at he
  rw [generateTimed_value] at he
  obtain ⟨mask, _, rfl⟩ := List.mem_map.mp he
  rfl

theorem lookup_spec {m : Prices} {r : Radices a} (t : Table m r) (mask : Mask a) :
    lookup t mask = ⟨mask, (movesTimed m r mask).1⟩ := by
  have he : lookup t mask ∈ (allTimed m r).1 := by
    rw [← t.data_ok]
    exact Array.getElem_mem_toList (key_lt t mask)
  exact (entry_spec m r (lookup t mask) he).trans
    (congrArg (fun k => (⟨k, (movesTimed m r k).1⟩ : CoalitionEnumeration.Entry r))
      (lookup_mask t mask))

def lookupTimed {m : Prices} {r : Radices a} (c : IndexedProgram.ArrayPrices)
    (subtract : Nat) (t : Table m r) (mask : Mask a) :
    CoalitionEnumeration.Entry r × Nat :=
  let i := maskKeyTimed m mask
  (t.data[t.data.size - 1 - i.1.val]'(key_lt t mask),
    i.2 + 2 * subtract + c.read + 2)

theorem lookupTimed_value {m : Prices} {r : Radices a} (c : IndexedProgram.ArrayPrices)
    (subtract : Nat) (t : Table m r) (mask : Mask a) :
    (lookupTimed c subtract t mask).1 = lookup t mask := rfl

theorem lookupTimed_cost {m : Prices} {r : Radices a} (c : IndexedProgram.ArrayPrices)
    (subtract : Nat) (t : Table m r) (mask : Mask a) :
    (lookupTimed c subtract t mask).2 =
      3 + (m.multiply + m.add + 4) * a + 2 * subtract + c.read := by
  simp only [lookupTimed, maskKeyTimed_cost]
  omega

private theorem entry_cast (r : Radices a) (e : CoalitionEnumeration.Entry r)
    (mask : Mask a) (xs : List (Profile (shape r mask)))
    (he : e = ⟨mask, xs⟩) (hm : e.1 = mask) :
    cast (congrArg (fun k => List (Profile (shape r k))) hm) e.2 = xs := by
  cases he
  rfl

def queryTimed {m : Prices} {r : Radices a} (c : IndexedProgram.ArrayPrices)
    (subtract : Nat) (t : Table m r) (mask : Mask a) :
    List (Profile (shape r mask)) × Nat :=
  let e := lookupTimed c subtract t mask
  (cast (congrArg (fun k => List (Profile (shape r k))) (lookup_mask t mask)) e.1.2,
    e.2 + 1)

theorem queryTimed_value {m : Prices} {r : Radices a} (c : IndexedProgram.ArrayPrices)
    (subtract : Nat) (t : Table m r) (mask : Mask a) :
    (queryTimed c subtract t mask).1 = (movesTimed m r mask).1 := by
  exact entry_cast r (lookup t mask) mask _ (lookup_spec t mask) (lookup_mask t mask)

theorem queryTimed_cost {m : Prices} {r : Radices a} (c : IndexedProgram.ArrayPrices)
    (subtract : Nat) (t : Table m r) (mask : Mask a) :
    (queryTimed c subtract t mask).2 =
      4 + (m.multiply + m.add + 4) * a + 2 * subtract + c.read := by
  simp only [queryTimed, lookupTimed_cost]
  omega

theorem queryTimed_rows {m : Prices} {r : Radices a} (c : IndexedProgram.ArrayPrices)
    (subtract : Nat) (t : Table m r) (mask : Mask a) :
    (queryTimed c subtract t mask).1.Nodup ∧
    (queryTimed c subtract t mask).1.length = volume (shape r mask) ∧
    ∀ p, p ∈ (queryTimed c subtract t mask).1 := by
  rw [queryTimed_value]
  exact ⟨movesTimed_nodup m r mask, movesTimed_length m r mask,
    movesTimed_complete m r mask⟩

end Path2.CoalitionCache
