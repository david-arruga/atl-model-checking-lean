import Path2.TransitionDirectory

/-!
Semantic and aggregate-size connection to the unchanged finite CGS contract.
States and agents are already Fin n / Fin a. The input supplies concrete rows,
not a transition callback. Correspondence certificates erase. The CGS-facing
query uses the prepared directory; global InputDecision wiring is still separate.
-/
namespace Path2.TransitionDirectoryCGS
open MixedRadix TransitionDirectory ATLExecutable ACGFiniteMoves
open ACGFiniteMoveVolume ACGFiniteEnumeration

variable {P : Type} {a n : Nat} (C : CGS P (Fin a) (Fin n))

structure Represents (raw : Raw (Fin n) a n) : Prop where
  shape_eq : ∀ s, (raw.row s).shape = JointProfile.shape C s
  transition_eq : ∀ s (p : JointProfile.Code C s),
    (raw.row s).read (cast (congrArg Profile (shape_eq s).symm) p) =
      C.tau s (JointProfile.decodeDecision C s p)

theorem row_volume {raw : Raw (Fin n) a n} (h : Represents C raw) (s : Fin n) :
    volume (raw.row s).shape = jointMoveCount C s := by
  rw [h.shape_eq s, JointProfile.volume_eq_jointMoveCount]

theorem mass_eq_dense_sum {raw : Raw (Fin n) a n} (h : Represents C raw) :
    mass raw.rows = ((List.finRange n).map (jointMoveCount C)).sum := by
  unfold mass
  rw [raw.rows_eq_map]
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro s hs
  exact row_volume C h s

theorem mass_eq_moveVolume {raw : Raw (Fin n) a n} (h : Represents C raw)
    (E : Listing C) : mass raw.rows = moveVolume C E := by
  rw [mass_eq_dense_sum C h]
  have hp : E.states.Perm (List.finRange n) :=
    (List.perm_ext_iff_of_nodup E.states_nodup (List.nodup_finRange n)).2 (by
      intro s
      simp [E.states_complete s])
  exact ((hp.map (jointMoveCount C)).sum_eq).symm

theorem state_count_le_mass {raw : Raw (Fin n) a n} (h : Represents C raw) :
    n ≤ mass raw.rows := by
  rw [mass_eq_dense_sum C h]
  have lower : ∀ xs : List (Fin n), xs.length ≤ (xs.map (jointMoveCount C)).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons s ss ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have hp := one_le_jointMoveCount C s
        omega
  simpa using lower (List.finRange n)

def queryTimed {raw : Raw (Fin n) a n} (m : Prices) (c : IndexedProgram.ArrayPrices)
    (h : Represents C raw) (t : Table raw) (s : Fin n) (p : JointProfile.Code C s) :
    Fin n × Nat :=
  let digits := cast (congrArg Profile (h.shape_eq s).symm) p
  let answer := TransitionDirectory.queryTimed m c t s digits
  (answer.1, answer.2 + 1)

theorem queryTimed_eq_tau {raw : Raw (Fin n) a n}
    (m : Prices) (c : IndexedProgram.ArrayPrices) (h : Represents C raw)
    (t : Table raw) (s : Fin n) (p : JointProfile.Code C s) :
    (queryTimed C m c h t s p).1 = C.tau s (JointProfile.decodeDecision C s p) := by
  unfold queryTimed
  rw [TransitionDirectory.queryTimed_value]
  exact h.transition_eq s p

theorem queryTimed_cost {raw : Raw (Fin n) a n}
    (m : Prices) (c : IndexedProgram.ArrayPrices) (h : Represents C raw)
    (t : Table raw) (s : Fin n) (p : JointProfile.Code C s) :
    (queryTimed C m c h t s p).2 =
      7 + (m.multiply + m.add + 4) * a + 2 * c.read := by
  simp only [queryTimed, TransitionDirectory.queryTimed_cost]
  omega

theorem queryTimed_combine {raw : Raw (Fin n) a n}
    (m : Prices) (c : IndexedProgram.ArrayPrices) (h : Represents C raw)
    (t : Table raw) (s : Fin n) (A : CoalitionCode (Fin a))
    (mu : CoalitionMoveCode C A s) (nu : CoalitionMoveCode C (flipCoal A) s) :
    (queryTimed C m c h t s (JointProfile.combine C s A mu nu)).1 =
      C.tau s (combineCodes C A s mu nu) := by
  rw [queryTimed_eq_tau, JointProfile.decode_combine]

theorem prepareTimed_cost_volume {raw : Raw (Fin n) a n}
    (m : Prices) (c : IndexedProgram.ArrayPrices) (h : Represents C raw) (E : Listing C) :
    (TransitionDirectory.prepareTimed m c raw).2 =
      3 + (c.reserveCell + c.push + 8 + (m.multiply + 3) * a) * n +
        (c.reserveCell + c.push + 3) * moveVolume C E := by
  rw [TransitionDirectory.prepareTimed_cost, mass_eq_moveVolume C h E]

theorem prepareTimed_unit_linear {raw : Raw (Fin n) a n}
    (h : Represents C raw) (E : Listing C) :
    (TransitionDirectory.prepareTimed unitPrices ⟨1, 1, 1⟩ raw).2 ≤
      3 + (15 + 4 * a) * moveVolume C E := by
  rw [prepareTimed_cost_volume C unitPrices ⟨1, 1, 1⟩ h E]
  have hn : n ≤ moveVolume C E := by
    rw [← mass_eq_moveVolume C h E]
    exact state_count_le_mass C h
  have hmul := Nat.mul_le_mul_left (10 + 4 * a) hn
  change 3 + (10 + 4 * a) * n + 5 * moveVolume C E ≤ _
  calc
    _ ≤ 3 + (10 + 4 * a) * moveVolume C E + 5 * moveVolume C E := by omega
    _ = 3 + (15 + 4 * a) * moveVolume C E := by ring

def prepareQueryTimed {raw : Raw (Fin n) a n}
    (m : Prices) (c : IndexedProgram.ArrayPrices) (h : Represents C raw)
    (s : Fin n) (p : JointProfile.Code C s) : Fin n × Nat :=
  let table := TransitionDirectory.prepareTimed m c raw
  let answer := queryTimed C m c h table.1 s p
  (answer.1, table.2 + answer.2 + 1)

theorem prepareQueryTimed_correct_cost {raw : Raw (Fin n) a n}
    (m : Prices) (c : IndexedProgram.ArrayPrices) (h : Represents C raw)
    (E : Listing C) (s : Fin n) (p : JointProfile.Code C s) :
    (prepareQueryTimed C m c h s p).1 = C.tau s (JointProfile.decodeDecision C s p) ∧
    (prepareQueryTimed C m c h s p).2 =
      11 + (c.reserveCell + c.push + 8 + (m.multiply + 3) * a) * n +
        (c.reserveCell + c.push + 3) * moveVolume C E +
        (m.multiply + m.add + 4) * a + 2 * c.read := by
  constructor
  · exact queryTimed_eq_tau C m c h _ s p
  · simp only [prepareQueryTimed, prepareTimed_cost_volume C m c h E, queryTimed_cost]
    omega

theorem prepareQueryTimed_unit_correct_bound {raw : Raw (Fin n) a n}
    (h : Represents C raw) (E : Listing C) (s : Fin n) (p : JointProfile.Code C s) :
    (prepareQueryTimed C unitPrices ⟨1, 1, 1⟩ h s p).1 =
      C.tau s (JointProfile.decodeDecision C s p) ∧
    (prepareQueryTimed C unitPrices ⟨1, 1, 1⟩ h s p).2 ≤
      13 + (15 + 4 * a) * moveVolume C E + 6 * a := by
  have hp := prepareTimed_unit_linear C h E
  simp only [unitPrices] at hp
  constructor
  · exact queryTimed_eq_tau C unitPrices ⟨1, 1, 1⟩ h _ s p
  · simp only [prepareQueryTimed, queryTimed_cost, unitPrices]
    omega

end Path2.TransitionDirectoryCGS
