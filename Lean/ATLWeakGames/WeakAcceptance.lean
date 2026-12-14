import ATLWeakGames.SharedIndexedGame
import ATLWeakGames.OriginWeakGame

/-!
# ATL satisfaction and the initial weak-game position

Compilation, transport of winning strategies and the equivalence of the two objectives
connect the initial weak-game verdict to truth of the formula.
-/
namespace ATLWeakGames.WeakAcceptance

open ATLExecutable ACGFiniteEnumeration ACGFiniteInitialIndex
open ACGFinitePipeline OriginGame OriginWeakGame SharedIndexedGame

variable {P Agt S : Type}
variable (C : CGS P Agt S)
variable [Fintype Agt] [DecidableEq Agt] [DecidableEq S]

def initialOrigin (p : Program P (CoalitionCode Agt)) (letter : S → P → Bool) :
    OVertex C p letter :=
  ⟨OriginArena.Vertex.state (initialState p) C.s0, trivial⟩

omit [DecidableEq S] in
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
  let : Fintype S := ⟨E.states.toFinset, fun s => List.mem_toFinset.mpr (E.states_complete s)⟩
  have h := compiled_shared_buchi_win_iff_weak_win C f letter
    (initialOrigin C (compileInput f) letter)
  rw [erase_initialOrigin] at h
  exact h.symm.trans (shared_initial_win_iff_accepts C (compileInput f) E letter hletter)

/-- Winning the initial weak-game position is equivalent to satisfaction of the decoded ATL
formula. -/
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

end ATLWeakGames.WeakAcceptance
