import Path2.CoalitionDirectory
import Path2.TransitionDirectoryCGS

/-! The global cache is prepared from concrete input row shapes. CGS agreement
is proof-only. The runtime query returns a concrete list by erased shape cast;
the semantic map to functional coalition codes has no runtime price here. -/
namespace Path2.CoalitionDirectoryCGS
open MixedRadix CoalitionProfile ATLExecutable ACGFiniteMoves
open ACGFiniteMoveVolume ACGFiniteEnumeration

variable {P : Type} {a n : Nat} (C : CGS P (Fin a) (Fin n))

theorem rows_positive {raw : TransitionDirectory.Raw (Fin n) a n}
    (h : TransitionDirectoryCGS.Represents C raw) :
    ∀ r ∈ raw.rows, Positive r.shape := by
  intro r hr
  rw [raw.rows_eq_map] at hr
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hr
  rw [h.shape_eq s]
  exact cgs_positive C s

theorem prepareTimed_unit_linear {raw : TransitionDirectory.Raw (Fin n) a n}
    (h : TransitionDirectoryCGS.Represents C raw) (E : Listing C) :
    (CoalitionDirectory.prepareTimed unitPrices ⟨1, 1, 1⟩ raw).2 ≤
      3 + (17 + 10 * a + (21 + 20 * a) * 2 ^ a) * moveVolume C E := by
  have hp := CoalitionDirectory.prepareTimed_unit_bound raw (rows_positive C h)
  have hn := TransitionDirectoryCGS.state_count_le_mass C h
  rw [TransitionDirectoryCGS.mass_eq_moveVolume C h E] at hp hn
  have hm := Nat.mul_le_mul_left (17 + 10 * a) hn
  ring_nf at hp hm ⊢
  omega

private theorem moves_cast (m : Prices) (r t : Radices a) (h : r = t) (mask : Mask a) :
    cast (congrArg (fun x => List (Profile (shape x mask))) h)
      (CoalitionEnumeration.movesTimed m r mask).1 =
      (CoalitionEnumeration.movesTimed m t mask).1 := by
  cases h
  rfl

def queryTimed {m : Prices} {raw : TransitionDirectory.Raw (Fin n) a n}
    (c : IndexedProgram.ArrayPrices) (subtract : Nat)
    (h : TransitionDirectoryCGS.Represents C raw) (t : CoalitionDirectory.Table m raw)
    (s : Fin n) (mask : Mask a) :
    List (Profile (shape (JointProfile.shape C s) mask)) × Nat :=
  let answer := CoalitionDirectory.queryTimed c subtract t s mask
  (cast (congrArg (fun x => List (Profile (shape x mask))) (h.shape_eq s)) answer.1,
    answer.2 + 1)

theorem queryTimed_value {m : Prices} {raw : TransitionDirectory.Raw (Fin n) a n}
    (c : IndexedProgram.ArrayPrices) (subtract : Nat)
    (h : TransitionDirectoryCGS.Represents C raw) (t : CoalitionDirectory.Table m raw)
    (s : Fin n) (mask : Mask a) :
    (queryTimed C c subtract h t s mask).1 =
      (CoalitionEnumeration.movesTimed m (JointProfile.shape C s) mask).1 := by
  exact (congrArg
    (cast (congrArg (fun x => List (Profile (shape x mask))) (h.shape_eq s)))
    (CoalitionDirectory.queryTimed_value c subtract t s mask)).trans
      (moves_cast m _ _ (h.shape_eq s) mask)

theorem queryTimed_semantic {m : Prices} {raw : TransitionDirectory.Raw (Fin n) a n}
    (c : IndexedProgram.ArrayPrices) (subtract : Nat)
    (h : TransitionDirectoryCGS.Represents C raw) (t : CoalitionDirectory.Table m raw)
    (s : Fin n) (mask : Mask a) :
    ((queryTimed C c subtract h t s mask).1.map (cgsMoveEquiv C s mask)) =
      CoalitionEnumeration.cgsMoves m C s mask := by
  rw [queryTimed_value]
  rfl

theorem queryTimed_length {m : Prices} {raw : TransitionDirectory.Raw (Fin n) a n}
    (c : IndexedProgram.ArrayPrices) (subtract : Nat)
    (h : TransitionDirectoryCGS.Represents C raw) (t : CoalitionDirectory.Table m raw)
    (s : Fin n) (mask : Mask a) :
    (queryTimed C c subtract h t s mask).1.length =
      coalitionMoveCount C (maskCode mask) s := by
  have hs := congrArg List.length (queryTimed_semantic C c subtract h t s mask)
  simpa only [List.length_map, CoalitionEnumeration.cgsMoves_length] using hs

theorem queryTimed_cost {m : Prices} {raw : TransitionDirectory.Raw (Fin n) a n}
    (c : IndexedProgram.ArrayPrices) (subtract : Nat)
    (h : TransitionDirectoryCGS.Represents C raw) (t : CoalitionDirectory.Table m raw)
    (s : Fin n) (mask : Mask a) :
    (queryTimed C c subtract h t s mask).2 =
      8 + (m.multiply + m.add + 4) * a + 2 * subtract + 2 * c.read := by
  simp only [queryTimed, CoalitionDirectory.queryTimed_cost]
  omega

def prepareQueryTimed (m : Prices) (c : IndexedProgram.ArrayPrices) (subtract : Nat)
    {raw : TransitionDirectory.Raw (Fin n) a n}
    (h : TransitionDirectoryCGS.Represents C raw) (s : Fin n) (mask : Mask a) :
    List (Profile (shape (JointProfile.shape C s) mask)) × Nat :=
  let table := CoalitionDirectory.prepareTimed m c raw
  let answer := queryTimed C c subtract h table.1 s mask
  (answer.1, table.2 + answer.2 + 1)

theorem prepareQueryTimed_unit_correct_bound {raw : TransitionDirectory.Raw (Fin n) a n}
    (h : TransitionDirectoryCGS.Represents C raw) (E : Listing C) (s : Fin n) (mask : Mask a) :
    (prepareQueryTimed C unitPrices ⟨1, 1, 1⟩ 1 h s mask).1 =
      (CoalitionEnumeration.movesTimed unitPrices (JointProfile.shape C s) mask).1 ∧
    (prepareQueryTimed C unitPrices ⟨1, 1, 1⟩ 1 h s mask).2 ≤
      16 + (17 + 10 * a + (21 + 20 * a) * 2 ^ a) * moveVolume C E + 6 * a := by
  have hp := prepareTimed_unit_linear C h E
  simp only [unitPrices] at hp
  constructor
  · exact queryTimed_value C ⟨1, 1, 1⟩ 1 h
      (CoalitionDirectory.prepareTimed unitPrices ⟨1, 1, 1⟩ raw).1 s mask
  · simp only [prepareQueryTimed, queryTimed_cost, unitPrices]
    omega

end Path2.CoalitionDirectoryCGS
