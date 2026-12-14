import ATLWeakGames.CoalitionAdapters
import ATLWeakGames.TransitionDirectoryCGS

/-!
# Successors of complementary moves

Combine the two moves into a joint tuple and use it to query the prepared transition row.
The bound includes both operations.
-/
namespace ATLWeakGames.CoalitionTransition
open MixedRadix CoalitionProfile ATLExecutable ACGFiniteMoves
open CoalitionAdapters TransitionDirectoryCGS

variable {P : Type} {a n : Nat} (C : CGS P (Fin a) (Fin n))

def queryTimed {raw : TransitionDirectory.Raw (Fin n) a n}
    (m : Prices) (c : IndexedProgram.ArrayPrices) (h : Represents C raw)
    (t : TransitionDirectory.Table raw) (s : Fin n) (mask : Mask a)
    (p : Profile (shape (JointProfile.shape C s) mask))
    (q : Profile (shape (JointProfile.shape C s) (MaskAdapters.flip mask))) : Fin n × Nat :=
  let joint := combineTimed (fun i => C.num_moves i s) mask p q
  let answer := TransitionDirectoryCGS.queryTimed C m c h t s joint.1
  (answer.1, joint.2 + answer.2 + 1)

theorem queryTimed_value {raw : TransitionDirectory.Raw (Fin n) a n}
    (m : Prices) (c : IndexedProgram.ArrayPrices) (h : Represents C raw)
    (t : TransitionDirectory.Table raw) (s : Fin n) (mask : Mask a)
    (p : Profile (shape (JointProfile.shape C s) mask))
    (q : Profile (shape (JointProfile.shape C s) (MaskAdapters.flip mask))) :
    (queryTimed C m c h t s mask p q).1 =
      C.tau s (combineCodes C (maskCode mask) s
        (cgsMoveEquiv C s mask p) (complementMove C s mask q)) := by
  unfold queryTimed
  rw [TransitionDirectoryCGS.queryTimed_eq_tau, combineTimed_decode]

theorem queryTimed_cost_le {raw : TransitionDirectory.Raw (Fin n) a n}
    (m : Prices) (c : IndexedProgram.ArrayPrices) (h : Represents C raw)
    (t : TransitionDirectory.Table raw) (s : Fin n) (mask : Mask a)
    (p : Profile (shape (JointProfile.shape C s) mask))
    (q : Profile (shape (JointProfile.shape C s) (MaskAdapters.flip mask))) :
    (queryTimed C m c h t s mask p q).2 ≤
      10 + (m.multiply + m.add + 19) * a + 7 * a * a + 2 * c.read := by
  have hj := combineTimed_cost_le (fun i => C.num_moves i s) mask p q
  simp only [queryTimed, TransitionDirectoryCGS.queryTimed_cost]
  ring_nf at hj ⊢
  omega

theorem queryTimed_unit_correct_bound {raw : TransitionDirectory.Raw (Fin n) a n}
    (h : Represents C raw) (t : TransitionDirectory.Table raw) (s : Fin n) (mask : Mask a)
    (p : Profile (shape (JointProfile.shape C s) mask))
    (q : Profile (shape (JointProfile.shape C s) (MaskAdapters.flip mask))) :
    (queryTimed C unitPrices ⟨1, 1, 1⟩ h t s mask p q).1 =
      C.tau s (combineCodes C (maskCode mask) s
        (cgsMoveEquiv C s mask p) (complementMove C s mask q)) ∧
    (queryTimed C unitPrices ⟨1, 1, 1⟩ h t s mask p q).2 ≤ 12 + 21 * a + 7 * a * a := by
  constructor
  · exact queryTimed_value C unitPrices ⟨1, 1, 1⟩ h t s mask p q
  · have ht := queryTimed_cost_le C unitPrices ⟨1, 1, 1⟩ h t s mask p q
    simp only [unitPrices] at ht ⊢
    omega

end ATLWeakGames.CoalitionTransition
