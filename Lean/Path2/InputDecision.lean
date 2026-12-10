import Path2.InputCompiler
import Path2.OriginPipeline

/-! Coded input to ATL Boolean: normalize and compile once, then build and solve
the actual returned Program once. All these source counters are summed.
The supplied finite CGS listing, Boolean labels, payload preparation and
backend realization of primitive prices remain an explicit input contract. -/
namespace Path2.InputDecision

open ATLExecutable ACGFiniteEnumeration ACGFiniteMoveVolume

variable {P Agt : Type} {n : Nat}
variable (C : CGS P Agt (Fin n))
variable [Fintype Agt] [DecidableEq Agt]

def runTimed (c : OriginPipeline.Prices) (f : Input P (CoalitionCode Agt))
    (E : Listing C) (letter : Fin n → P → Bool) : Bool × Nat :=
  let compiled := InputCompiler.compileTimed f
  let answer := OriginPipeline.runTimed C compiled.1 c E letter
  (answer.1, compiled.2 + answer.2 + 1)

theorem runTimed_value (c : OriginPipeline.Prices) (f : Input P (CoalitionCode Agt))
    (E : Listing C) (letter : Fin n → P → Bool) :
    (runTimed C c f E letter).1 =
      (OriginPipeline.runTimed C (compileInput f) c E letter).1 := by
  simp only [runTimed, InputCompiler.compileTimed_value]

theorem runTimed_cost (c : OriginPipeline.Prices) (f : Input P (CoalitionCode Agt))
    (E : Listing C) (letter : Fin n → P → Bool) :
    (runTimed C c f E letter).2 = (InputCompiler.compileTimed f).2 +
      (OriginPipeline.runTimed C (compileInput f) c E letter).2 + 1 := by
  simp only [runTimed, InputCompiler.compileTimed_value]

theorem runTimed_true_iff_models (c : OriginPipeline.Prices) (f : Input P (CoalitionCode Agt))
    (E : Listing C) (letter : Fin n → P → Bool)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a) :
    (runTimed C c f E letter).1 = true ↔ models C C.s0 (inputMeaning decodeCoal f) := by
  rw [runTimed_value]
  exact OriginPipeline.compiled_runTimed_true_iff_models C c f E letter hletter

theorem runTimed_false_iff_not_models (c : OriginPipeline.Prices) (f : Input P (CoalitionCode Agt))
    (E : Listing C) (letter : Fin n → P → Bool)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a) :
    (runTimed C c f E letter).1 = false ↔ ¬ models C C.s0 (inputMeaning decodeCoal f) := by
  rw [runTimed_value]
  exact OriginPipeline.compiled_runTimed_false_iff_not_models C c f E letter hletter

theorem runTimed_cost_separated (c : OriginPipeline.Prices) (f : Input P (CoalitionCode Agt))
    (E : Listing C) (letter : Fin n → P → Bool) :
    (runTimed C c f E letter).2 ≤ OriginPipeline.constant c + 2 + 4 * inputNodeCount f +
      OriginPipeline.coefficient c * inputNodeCount f * moveVolume C E := by
  have hc := InputCompiler.compileTimed_linear f
  have hp := OriginPipeline.compiled_runTimed_linear C c f E letter
  rw [runTimed_cost]
  omega

theorem runTimed_linear (c : OriginPipeline.Prices) (f : Input P (CoalitionCode Agt))
    (E : Listing C) (letter : Fin n → P → Bool) :
    (runTimed C c f E letter).2 ≤ OriginPipeline.constant c + 2 +
      (OriginPipeline.coefficient c + 4) * inputNodeCount f * moveVolume C E := by
  have h := runTimed_cost_separated C c f E letter
  have hT := OriginOccurrenceIndex.one_le_moveVolume C E
  have hN := Nat.mul_le_mul_left (inputNodeCount f) hT
  have h4 := Nat.mul_le_mul_left 4 hN
  nlinarith

theorem runTimed_unit_cost_separated (f : Input P (CoalitionCode Agt))
    (E : Listing C) (letter : Fin n → P → Bool) :
    (runTimed C OriginPipeline.unitPrices f E letter).2 ≤
      803 + 4 * inputNodeCount f + 52047 * inputNodeCount f * moveVolume C E := by
  simpa only [OriginPipeline.unit_constant, OriginPipeline.unit_coefficient] using
    runTimed_cost_separated C OriginPipeline.unitPrices f E letter

theorem runTimed_unit_linear (f : Input P (CoalitionCode Agt))
    (E : Listing C) (letter : Fin n → P → Bool) :
    (runTimed C OriginPipeline.unitPrices f E letter).2 ≤
      803 + 52051 * inputNodeCount f * moveVolume C E := by
  simpa only [OriginPipeline.unit_constant, OriginPipeline.unit_coefficient] using
    runTimed_linear C OriginPipeline.unitPrices f E letter

theorem correct_cost (c : OriginPipeline.Prices) (f : Input P (CoalitionCode Agt))
    (E : Listing C) (letter : Fin n → P → Bool)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a) :
    let result := runTimed C c f E letter
    (result.1 = true ↔ models C C.s0 (inputMeaning decodeCoal f)) ∧
      result.2 ≤ OriginPipeline.constant c + 2 +
        (OriginPipeline.coefficient c + 4) * inputNodeCount f * moveVolume C E :=
  ⟨runTimed_true_iff_models C c f E letter hletter, runTimed_linear C c f E letter⟩

theorem unit_correct_cost (f : Input P (CoalitionCode Agt))
    (E : Listing C) (letter : Fin n → P → Bool)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a) :
    let result := runTimed C OriginPipeline.unitPrices f E letter
    (result.1 = true ↔ models C C.s0 (inputMeaning decodeCoal f)) ∧
      result.2 ≤ 803 + 52051 * inputNodeCount f * moveVolume C E :=
  ⟨runTimed_true_iff_models C OriginPipeline.unitPrices f E letter hletter,
    runTimed_unit_linear C f E letter⟩

end Path2.InputDecision
