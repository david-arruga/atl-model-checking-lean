import Path2.SharedIndexedGame
import Path2.OriginWeakGame

/-!
Initial-state semantic composition for the compiled origin weak game.
The ACG Program is the actual intermediate object. The explicit finite-CGS
listing and Boolean labeling compatibility are parameters, not inferred cost
bounds. Abstract ATL coalition encoding remains a logical specialization;
coded `Input` is the executable-facing compiler input.

This is correctness of the game reduction, not yet a weak-game decision
algorithm, graph-size theorem, or whole-execution complexity certificate.
-/
namespace Path2.WeakAcceptance

open ATLExecutable ACGFiniteEnumeration ACGFiniteInitialIndex
open ACGFinitePipeline OriginGame OriginWeakGame SharedIndexedGame

variable {P Agt S : Type}
variable (C : CGS P Agt S)
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

def initialOrigin (p : Program P (CoalitionCode Agt)) (letter : S → P → Bool) :
    OVertex C p letter :=
  ⟨OriginArena.Vertex.state (initialState p) C.s0, trivial⟩

theorem erase_initialOrigin (p : Program P (CoalitionCode Agt))
    (letter : S → P → Bool) :
    eraseValid C p letter (initialOrigin C p letter) = initialVertex C p := rfl

theorem compiled_weak_initial_iff_accepts
    (f : Input P (CoalitionCode Agt)) (E : Listing C) (letter : S → P → Bool)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a) :
    WinningRegionAcc
      (weakGame C (compileInput f) letter (inputNodeCount f + 1))
      (initialOrigin C (compileInput f) letter) ↔
        AcceptsCGS C (programACG decodeCoal flipCoal (compileInput f)) := by
  have h := compiled_shared_buchi_win_iff_weak_win C f letter
    (initialOrigin C (compileInput f) letter)
  rw [erase_initialOrigin] at h
  exact h.symm.trans (shared_initial_win_iff_accepts C (compileInput f) E letter hletter)

theorem compiled_weak_initial_iff_models
    (f : Input P (CoalitionCode Agt)) (E : Listing C) (letter : S → P → Bool)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a) :
    WinningRegionAcc
      (weakGame C (compileInput f) letter (inputNodeCount f + 1))
      (initialOrigin C (compileInput f) letter) ↔
        models C C.s0 (inputMeaning decodeCoal f) :=
  (compiled_weak_initial_iff_accepts C f E letter hletter).trans
    (boolean_input_accepts_iff f C)

theorem atl_weak_initial_iff_models
    (f : ATLForm P Agt) (E : Listing C) (letter : S → P → Bool)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a) :
    WinningRegionAcc
      (weakGame C (encodedProgram f) letter (ATLCompilation.inputSize f + 1))
      (initialOrigin C (encodedProgram f) letter) ↔ models C C.s0 f := by
  have h := (compiled_weak_initial_iff_accepts C (encodeInput encodeCoal f)
    E letter hletter).trans (atl_encoded_accepts_iff f C)
  simpa only [encodedProgram, encodeInput_size] using h

end Path2.WeakAcceptance
