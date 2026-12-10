import Path2.CoalitionListViews
import Path2.InputDecision

/-! Concrete-mask formula payloads become retained ordinary Boolean functions
once per strategic occurrence. The actual returned formula feeds InputDecision.
This entry still has InputDecision's supplied model-interface price contract;
it does not install the new state/mask directories in the origin consumers. -/
namespace Path2.MaskInput
open ATLExecutable CoalitionProfile ACGFiniteEnumeration ACGFiniteMoveVolume

variable {P : Type} {a : Nat}

/-- Semantic reference, not a second runtime mapping. -/
def mapped : Input P (Mask a) → Input P (CoalitionCode (Fin a))
  | .top => .top
  | .bot => .bot
  | .prop p => .prop p
  | .neg f => .neg (mapped f)
  | .or f g => .or (mapped f) (mapped g)
  | .ax m f => .ax (maskCode m) (mapped f)
  | .ag m f => .ag (maskCode m) (mapped f)
  | .au m f g => .au (maskCode m) (mapped f) (mapped g)

def coalitionCount : Input P (Mask a) → Nat
  | .top | .bot | .prop _ => 0
  | .neg f => coalitionCount f
  | .or f g => coalitionCount f + coalitionCount g
  | .ax _ f | .ag _ f => 1 + coalitionCount f
  | .au _ f g => 1 + coalitionCount f + coalitionCount g

def mapTimed : Input P (Mask a) → Input P (CoalitionCode (Fin a)) × Nat
  | .top => (.top, 1)
  | .bot => (.bot, 1)
  | .prop p => (.prop p, 1)
  | .neg f =>
      let x := mapTimed f
      (.neg x.1, x.2 + 1)
  | .or f g =>
      let x := mapTimed f
      let y := mapTimed g
      (.or x.1 y.1, x.2 + y.2 + 1)
  | .ax m f =>
      let code := CoalitionListViews.maskViewTimed m
      let x := mapTimed f
      (.ax code.1 x.1, code.2 + x.2 + 2)
  | .ag m f =>
      let code := CoalitionListViews.maskViewTimed m
      let x := mapTimed f
      (.ag code.1 x.1, code.2 + x.2 + 2)
  | .au m f g =>
      let code := CoalitionListViews.maskViewTimed m
      let x := mapTimed f
      let y := mapTimed g
      (.au code.1 x.1 y.1, code.2 + x.2 + y.2 + 2)

theorem mapTimed_value (f : Input P (Mask a)) : (mapTimed f).1 = mapped f := by
  induction f <;> simp_all only [mapTimed, mapped, CoalitionListViews.maskViewTimed_value]

theorem mapped_size (f : Input P (Mask a)) : inputNodeCount (mapped f) = inputNodeCount f := by
  induction f <;> simp_all only [mapped, inputNodeCount]

theorem mapped_meaning (f : Input P (Mask a)) :
    inputMeaning decodeCoal (mapped f) = inputMeaning (fun m => decodeCoal (maskCode m)) f := by
  induction f <;> simp_all only [mapped, inputMeaning]

theorem coalitionCount_le (f : Input P (Mask a)) : coalitionCount f ≤ inputNodeCount f := by
  induction f <;> simp_all only [coalitionCount, inputNodeCount] <;> omega

theorem mapTimed_cost (f : Input P (Mask a)) :
    (mapTimed f).2 = inputNodeCount f + 2 * coalitionCount f := by
  induction f <;> simp_all only [mapTimed, coalitionCount, inputNodeCount,
    CoalitionListViews.maskViewTimed_cost] <;> omega

theorem mapTimed_linear (f : Input P (Mask a)) : (mapTimed f).2 ≤ 3 * inputNodeCount f := by
  rw [mapTimed_cost]
  have h := coalitionCount_le f
  omega

theorem mapTimed_size (f : Input P (Mask a)) :
    inputNodeCount (mapTimed f).1 = inputNodeCount f := by rw [mapTimed_value, mapped_size]

theorem mapTimed_meaning (f : Input P (Mask a)) :
    inputMeaning decodeCoal (mapTimed f).1 = inputMeaning (fun m => decodeCoal (maskCode m)) f := by
  rw [mapTimed_value, mapped_meaning]

variable {n : Nat} (C : CGS P (Fin a) (Fin n))

def runTimed (c : OriginPipeline.Prices) (f : Input P (Mask a))
    (E : Listing C) (letter : Fin n → P → Bool) : Bool × Nat :=
  let mappedInput := mapTimed f
  let answer := InputDecision.runTimed C c mappedInput.1 E letter
  (answer.1, mappedInput.2 + answer.2 + 1)

theorem runTimed_true_iff_models (c : OriginPipeline.Prices) (f : Input P (Mask a))
    (E : Listing C) (letter : Fin n → P → Bool)
    (hletter : ∀ s p, letter s p = true ↔ C.labeling s p) :
    (runTimed C c f E letter).1 = true ↔
      models C C.s0 (inputMeaning (fun m => decodeCoal (maskCode m)) f) := by
  change (InputDecision.runTimed C c (mapTimed f).1 E letter).1 = true ↔ _
  rw [InputDecision.runTimed_true_iff_models C c (mapTimed f).1 E letter hletter,
    mapTimed_meaning]

theorem runTimed_cost_separated (c : OriginPipeline.Prices) (f : Input P (Mask a))
    (E : Listing C) (letter : Fin n → P → Bool) :
    (runTimed C c f E letter).2 ≤ OriginPipeline.constant c + 3 + 7 * inputNodeCount f +
      OriginPipeline.coefficient c * inputNodeCount f * moveVolume C E := by
  have hm := mapTimed_linear f
  have hd := InputDecision.runTimed_cost_separated C c (mapTimed f).1 E letter
  rw [mapTimed_size] at hd
  change (mapTimed f).2 + (InputDecision.runTimed C c (mapTimed f).1 E letter).2 + 1 ≤ _
  omega

theorem runTimed_linear (c : OriginPipeline.Prices) (f : Input P (Mask a))
    (E : Listing C) (letter : Fin n → P → Bool) :
    (runTimed C c f E letter).2 ≤ OriginPipeline.constant c + 3 +
      (OriginPipeline.coefficient c + 7) * inputNodeCount f * moveVolume C E := by
  have ht := runTimed_cost_separated C c f E letter
  have hN := Nat.mul_le_mul_left (inputNodeCount f) (OriginOccurrenceIndex.one_le_moveVolume C E)
  have h7 := Nat.mul_le_mul_left 7 hN
  ring_nf at ht h7 ⊢
  omega

theorem unit_correct_cost (f : Input P (Mask a)) (E : Listing C) (letter : Fin n → P → Bool)
    (hletter : ∀ s p, letter s p = true ↔ C.labeling s p) :
    let result := runTimed C OriginPipeline.unitPrices f E letter
    (result.1 = true ↔ models C C.s0 (inputMeaning (fun m => decodeCoal (maskCode m)) f)) ∧
      result.2 ≤ 804 + 52054 * inputNodeCount f * moveVolume C E := by
  constructor
  · exact runTimed_true_iff_models C OriginPipeline.unitPrices f E letter hletter
  · simpa only [OriginPipeline.unit_constant, OriginPipeline.unit_coefficient] using
      runTimed_linear C OriginPipeline.unitPrices f E letter

end Path2.MaskInput
