import ATLWeakGames.PayloadMap
import ATLWeakGames.MaskInput

/-!
# The automaton represented by a mask program

Changing coalition representations commutes with compilation. The resulting program denotes
an ACG whose accepting runs characterize satisfaction at every starting state.
-/
namespace ATLWeakGames.MaskProgram
open ATLExecutable CoalitionProfile

variable {P : Type} {a : Nat}

def erased (p : Program P (Mask a)) : Program P (CoalitionCode (Fin a)) :=
  PayloadMap.program maskCode p

theorem input_map (f : Input P (Mask a)) :
    PayloadMap.input maskCode f = MaskInput.mapped f := by
  induction f <;> simp_all only [PayloadMap.input, MaskInput.mapped]

theorem compiled_erasure (f : Input P (Mask a)) :
    erased (compileInput f) = compileInput (MaskInput.mapped f) := by
  rw [← input_map]
  exact (PayloadMap.compileInput_map maskCode f).symm

structure Bundle (f : Input P (Mask a)) where
  program : Program P (Mask a)
  compiled : program = compileInput f
  table : IndexedProgram.Table program

def prepareTimed (c : IndexedProgram.ArrayPrices) (f : Input P (Mask a)) : Bundle f × Nat :=
  let compiled := InputCompiler.compileTimed f
  let indexed := IndexedProgram.prepareTimed c compiled.1
  (⟨compiled.1, InputCompiler.compileTimed_value f, indexed.1⟩,
    compiled.2 + indexed.2 + 1)

theorem prepareTimed_program (c : IndexedProgram.ArrayPrices) (f : Input P (Mask a)) :
    (prepareTimed c f).1.program = compileInput f := (prepareTimed c f).1.compiled

theorem prepareTimed_erasure (c : IndexedProgram.ArrayPrices) (f : Input P (Mask a)) :
    erased (prepareTimed c f).1.program = compileInput (MaskInput.mapped f) := by
  rw [prepareTimed_program, compiled_erasure]

theorem prepareTimed_root (c : IndexedProgram.ArrayPrices) (f : Input P (Mask a)) :
    (prepareTimed c f).1.program.root = (compileInput (MaskInput.mapped f)).root := by
  rw [← prepareTimed_erasure c f]
  rfl

theorem prepareTimed_rows (c : IndexedProgram.ArrayPrices) (f : Input P (Mask a)) :
    (prepareTimed c f).1.program.store.rows.map (PayloadMap.node maskCode) =
      (compileInput (MaskInput.mapped f)).store.rows := by
  rw [← prepareTimed_erasure c f]
  rfl

theorem prepareTimed_states (c : IndexedProgram.ArrayPrices) (f : Input P (Mask a)) :
    2 * (prepareTimed c f).1.program.store.next ≤ 4 * inputNodeCount f := by
  rw [prepareTimed_program]
  exact compileInput_linear_states f

theorem prepareTimed_bound (c : IndexedProgram.ArrayPrices) (f : Input P (Mask a)) :
    (prepareTimed c f).2 ≤
      4 + (4 + 2 * (c.reserveCell + c.push + 3)) * inputNodeCount f := by
  have hc := InputCompiler.compileTimed_linear f
  have hi := IndexedProgram.prepareTimed_compiled_bound c f
  rw [← InputCompiler.compileTimed_value f] at hi
  change (InputCompiler.compileTimed f).2 +
    (IndexedProgram.prepareTimed c (InputCompiler.compileTimed f).1).2 + 1 ≤ _
  nlinarith

theorem mask_flip_correct (m : Mask a) :
    decodeCoal (maskCode (MaskAdapters.flip m)) = complement (decodeCoal (maskCode m)) := by
  rw [MaskAdapters.flip_code]
  exact flipCoal_correct (maskCode m)

/-- The ACG denoted by the prepared program accepts from a state exactly when the decoded
input holds there. The CGS state space need not be finite. -/
theorem prepareTimed_accepts_iff {S : Type} (c : IndexedProgram.ArrayPrices)
    (f : Input P (Mask a)) (G : CGS P (Fin a) S) (s : S) :
    AcceptsCGSByRunFrom G
      (programACG (fun m => decodeCoal (maskCode m)) MaskAdapters.flip (prepareTimed c f).1.program)
      (programACG (fun m => decodeCoal (maskCode m)) MaskAdapters.flip
        (prepareTimed c f).1.program).q0 s ↔
      models G s (inputMeaning (fun m => decodeCoal (maskCode m)) f) := by
  rw [prepareTimed_program]
  exact input_run_correct (fun m => decodeCoal (maskCode m)) MaskAdapters.flip
    mask_flip_correct f G s

end ATLWeakGames.MaskProgram
