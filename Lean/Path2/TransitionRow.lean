import Path2.JointProfile

/-!
One state row of an explicit transition input, in mixed-radix index order.
The prepared array is actually read after encoding the supplied concrete tuple.
This is a row component, not yet the global state directory or a replacement
of the CGS callback in InputDecision. Input shape and correspondence erase;
no runtime validator or cost for functional-to-tuple conversion is claimed.
-/
namespace Path2.TransitionRow
open MixedRadix ATLExecutable ACGFiniteMoves

variable {X : Type} {a : Nat} {r : Radices a}

structure Raw (X : Type) {a : Nat} (r : Radices a) where
  cells : List X
  length_ok : cells.length = volume r

def Raw.read (raw : Raw X r) (p : Profile r) : X :=
  raw.cells[(encode r p).val]'(by rw [raw.length_ok]; exact (encode r p).isLt)

structure Table (raw : Raw X r) where
  data : Array X
  data_ok : data.toList = raw.cells

theorem Table.size_eq {raw : Raw X r} (t : Table raw) : t.data.size = volume r := by
  have h := congrArg List.length t.data_ok
  simpa only [Array.length_toList, raw.length_ok] using h

/-- Compute the actual reservation size once; retain and charge that result. -/
def prepareTimed (m : Prices) (c : IndexedProgram.ArrayPrices) (raw : Raw X r) :
    Table raw × Nat :=
  let size := volumeTimed m r
  let result := DenseInputTable.fillTimed c raw.cells (Array.mkEmpty size.1)
  (⟨result.1, by simpa [result] using
      DenseInputTable.fillTimed_toList c raw.cells (Array.mkEmpty size.1)⟩,
    size.2 + result.2 + c.reserveCell * size.1 + 2)

theorem prepareTimed_cells (m : Prices) (c : IndexedProgram.ArrayPrices)
    (raw : Raw X r) : (prepareTimed m c raw).1.data.toList = raw.cells :=
  (prepareTimed m c raw).1.data_ok

theorem prepareTimed_cost (m : Prices) (c : IndexedProgram.ArrayPrices)
    (raw : Raw X r) :
    (prepareTimed m c raw).2 =
      4 + (m.multiply + 3) * a + (c.reserveCell + c.push + 3) * volume r := by
  simp only [prepareTimed, volumeTimed_cost, volumeTimed_value,
    DenseInputTable.fillTimed_cost, raw.length_ok, Nat.add_mul]
  omega

def queryTimed {raw : Raw X r} (m : Prices) (c : IndexedProgram.ArrayPrices)
    (t : Table raw) (p : Profile r) : X × Nat :=
  let i := encodeTimed m r p
  (t.data[i.1.val]'(by rw [t.size_eq]; exact i.1.isLt), i.2 + c.read + 2)

theorem queryTimed_value {raw : Raw X r} (m : Prices) (c : IndexedProgram.ArrayPrices)
    (t : Table raw) (p : Profile r) : (queryTimed m c t p).1 = raw.read p := by
  have h := congrArg (fun xs : List X => xs[(encode r p).val]?) t.data_ok
  have ht : (encode r p).val < t.data.size := by rw [t.size_eq]; exact (encode r p).isLt
  have hr : (encode r p).val < raw.cells.length := by
    rw [raw.length_ok]; exact (encode r p).isLt
  simp only [Array.getElem?_toList, Array.getElem?_eq_getElem ht,
    List.getElem?_eq_getElem hr] at h
  simpa only [queryTimed, encodeTimed_value, Raw.read] using Option.some.inj h

theorem queryTimed_cost {raw : Raw X r} (m : Prices) (c : IndexedProgram.ArrayPrices)
    (t : Table raw) (p : Profile r) :
    (queryTimed m c t p).2 = 3 + (m.multiply + m.add + 4) * a + c.read := by
  simp only [queryTimed, encodeTimed_cost]
  omega

def prepareQueryTimed (m : Prices) (c : IndexedProgram.ArrayPrices)
    (raw : Raw X r) (p : Profile r) : X × Nat :=
  let table := prepareTimed m c raw
  let result := queryTimed m c table.1 p
  (result.1, table.2 + result.2 + 1)

theorem prepareQueryTimed_correct_cost (m : Prices) (c : IndexedProgram.ArrayPrices)
    (raw : Raw X r) (p : Profile r) :
    (prepareQueryTimed m c raw p).1 = raw.read p ∧
    (prepareQueryTimed m c raw p).2 =
      8 + (m.multiply + 3) * a + (m.multiply + m.add + 4) * a +
        (c.reserveCell + c.push + 3) * volume r + c.read := by
  constructor
  · exact queryTimed_value m c _ p
  · simp only [prepareQueryTimed, prepareTimed_cost, queryTimed_cost]
    omega

theorem prepareQueryTimed_unit_correct_cost (raw : Raw X r) (p : Profile r) :
    (prepareQueryTimed unitPrices ⟨1, 1, 1⟩ raw p).1 = raw.read p ∧
    (prepareQueryTimed unitPrices ⟨1, 1, 1⟩ raw p).2 = 9 + 10 * a + 5 * volume r := by
  have h := prepareQueryTimed_correct_cost unitPrices ⟨1, 1, 1⟩ raw p
  constructor
  · exact h.1
  · rw [h.2]
    simp only [unitPrices]
    omega

variable {P S : Type} (C : CGS P (Fin a) S) (s : S)

/-- Semantic agreement is an input contract, not a runtime callback. -/
def Represents (raw : Raw S (JointProfile.shape C s)) : Prop :=
  ∀ p, raw.read p = C.tau s (JointProfile.decodeDecision C s p)

theorem query_eq_tau (m : Prices) (c : IndexedProgram.ArrayPrices)
    (raw : Raw S (JointProfile.shape C s)) (h : Represents C s raw)
    (t : Table raw) (p : JointProfile.Code C s) :
    (queryTimed m c t p).1 = C.tau s (JointProfile.decodeDecision C s p) := by
  rw [queryTimed_value, h p]

theorem query_combine_eq_tau (m : Prices) (c : IndexedProgram.ArrayPrices)
    (raw : Raw S (JointProfile.shape C s)) (h : Represents C s raw)
    (t : Table raw) (A : CoalitionCode (Fin a))
    (mu : CoalitionMoveCode C A s) (nu : CoalitionMoveCode C (flipCoal A) s) :
    (queryTimed m c t (JointProfile.combine C s A mu nu)).1 =
      C.tau s (combineCodes C A s mu nu) := by
  rw [query_eq_tau C s m c raw h, JointProfile.decode_combine]

end Path2.TransitionRow
