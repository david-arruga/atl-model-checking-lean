import Path2.DenseInputTable
import Path2.InputDecision

/-!
Prepare an explicit Boolean label matrix and pass its actual array reader to
the existing coded-input decision. Both counters are charged. Label callback
prices are replaced by the prepared reader's source cost, not left at one.

This finite-alphabet entry specializes, without altering, the earlier generic
theorems. Input parsing/dense conversion, Listing generation, move/transition
representation and backend array/word prices are still outside this result.
-/
namespace Path2.LabelInputDecision

open ATLExecutable ACGFiniteEnumeration ACGFiniteMoveVolume

def prices (c : OriginPipeline.Prices) (a : IndexedProgram.ArrayPrices) :
    OriginPipeline.Prices :=
  { c with construction :=
    { c.construction with preparation :=
      { c.construction.preparation with vertices :=
        { c.construction.preparation.vertices with base :=
          { c.construction.preparation.vertices.base with support :=
            { c.construction.preparation.vertices.base.support with letter := a.read + 3 } } } } } }

theorem prices_letter (c : OriginPipeline.Prices) (a : IndexedProgram.ArrayPrices) :
    (prices c a).construction.preparation.vertices.base.support.letter = a.read + 3 := rfl

theorem query_price_paid {n k : Nat} (c : OriginPipeline.Prices)
    (a : IndexedProgram.ArrayPrices) {raw : DenseInputTable.Raw Bool n k}
    (t : DenseInputTable.Table raw) (s : Fin n) (p : Fin k) :
    (DenseInputTable.queryTimed a t s p).2 =
      (prices c a).construction.preparation.vertices.base.support.letter := rfl

def unitArrayPrices : IndexedProgram.ArrayPrices := ⟨1, 1, 1⟩

theorem unit_constant :
    OriginPipeline.constant (prices OriginPipeline.unitPrices unitArrayPrices) = 801 := rfl

theorem unit_coefficient :
    OriginPipeline.coefficient (prices OriginPipeline.unitPrices unitArrayPrices) = 52107 := rfl

variable {Agt : Type} {n k : Nat}
variable (C : CGS (Fin k) Agt (Fin n))
variable [Fintype Agt] [DecidableEq Agt]

def runTimed (c : OriginPipeline.Prices) (a : IndexedProgram.ArrayPrices)
    (f : Input (Fin k) (CoalitionCode Agt)) (E : Listing C)
    (raw : DenseInputTable.Raw Bool n k) : Bool × Nat :=
  let labels := DenseInputTable.prepareTimed a raw
  let answer := InputDecision.runTimed C (prices c a) f E
    (fun s p => (DenseInputTable.queryTimed a labels.1 s p).1)
  (answer.1, labels.2 + answer.2 + 1)

theorem prepared_letter (a : IndexedProgram.ArrayPrices) (raw : DenseInputTable.Raw Bool n k) :
    (fun s p => (DenseInputTable.queryTimed a (DenseInputTable.prepareTimed a raw).1 s p).1) =
      raw.read := by
  funext s p
  exact DenseInputTable.prepared_query_value a raw s p

theorem runTimed_value (c : OriginPipeline.Prices) (a : IndexedProgram.ArrayPrices)
    (f : Input (Fin k) (CoalitionCode Agt)) (E : Listing C)
    (raw : DenseInputTable.Raw Bool n k) :
    (runTimed C c a f E raw).1 = (InputDecision.runTimed C (prices c a) f E raw.read).1 := by
  simp only [runTimed, prepared_letter]

theorem runTimed_cost (c : OriginPipeline.Prices) (a : IndexedProgram.ArrayPrices)
    (f : Input (Fin k) (CoalitionCode Agt)) (E : Listing C)
    (raw : DenseInputTable.Raw Bool n k) :
    (runTimed C c a f E raw).2 = (DenseInputTable.prepareTimed a raw).2 +
      (InputDecision.runTimed C (prices c a) f E raw.read).2 + 1 := by
  simp only [runTimed, prepared_letter]

theorem runTimed_true_iff_models (c : OriginPipeline.Prices) (a : IndexedProgram.ArrayPrices)
    (f : Input (Fin k) (CoalitionCode Agt)) (E : Listing C)
    (raw : DenseInputTable.Raw Bool n k)
    (hlabels : ∀ s p, raw.read s p = true ↔ C.labeling s p) :
    (runTimed C c a f E raw).1 = true ↔ models C C.s0 (inputMeaning decodeCoal f) := by
  rw [runTimed_value]
  exact InputDecision.runTimed_true_iff_models C (prices c a) f E raw.read hlabels

theorem runTimed_false_iff_not_models (c : OriginPipeline.Prices) (a : IndexedProgram.ArrayPrices)
    (f : Input (Fin k) (CoalitionCode Agt)) (E : Listing C)
    (raw : DenseInputTable.Raw Bool n k)
    (hlabels : ∀ s p, raw.read s p = true ↔ C.labeling s p) :
    (runTimed C c a f E raw).1 = false ↔ ¬ models C C.s0 (inputMeaning decodeCoal f) := by
  rw [runTimed_value]
  exact InputDecision.runTimed_false_iff_not_models C (prices c a) f E raw.read hlabels

theorem runTimed_linear (c : OriginPipeline.Prices) (a : IndexedProgram.ArrayPrices)
    (f : Input (Fin k) (CoalitionCode Agt)) (E : Listing C)
    (raw : DenseInputTable.Raw Bool n k) :
    (runTimed C c a f E raw).2 ≤ OriginPipeline.constant (prices c a) + 6 +
      (a.reserveCell + a.push + 3) * (n * k) +
      (OriginPipeline.coefficient (prices c a) + 4) * inputNodeCount f * moveVolume C E := by
  have h := InputDecision.runTimed_linear C (prices c a) f E raw.read
  rw [runTimed_cost, DenseInputTable.prepareTimed_cost]
  omega

theorem runTimed_unit_linear (f : Input (Fin k) (CoalitionCode Agt)) (E : Listing C)
    (raw : DenseInputTable.Raw Bool n k) :
    (runTimed C OriginPipeline.unitPrices unitArrayPrices f E raw).2 ≤
      807 + 5 * (n * k) + 52111 * inputNodeCount f * moveVolume C E := by
  have h := runTimed_linear C OriginPipeline.unitPrices unitArrayPrices f E raw
  rw [unit_constant, unit_coefficient] at h
  simpa only [unitArrayPrices, Nat.reduceAdd] using h

theorem correct_cost (c : OriginPipeline.Prices) (a : IndexedProgram.ArrayPrices)
    (f : Input (Fin k) (CoalitionCode Agt)) (E : Listing C)
    (raw : DenseInputTable.Raw Bool n k)
    (hlabels : ∀ s p, raw.read s p = true ↔ C.labeling s p) :
    let result := runTimed C c a f E raw
    (result.1 = true ↔ models C C.s0 (inputMeaning decodeCoal f)) ∧
      result.2 ≤ OriginPipeline.constant (prices c a) + 6 +
        (a.reserveCell + a.push + 3) * (n * k) +
        (OriginPipeline.coefficient (prices c a) + 4) * inputNodeCount f * moveVolume C E :=
  ⟨runTimed_true_iff_models C c a f E raw hlabels, runTimed_linear C c a f E raw⟩

theorem unit_correct_cost (f : Input (Fin k) (CoalitionCode Agt)) (E : Listing C)
    (raw : DenseInputTable.Raw Bool n k)
    (hlabels : ∀ s p, raw.read s p = true ↔ C.labeling s p) :
    let result := runTimed C OriginPipeline.unitPrices unitArrayPrices f E raw
    (result.1 = true ↔ models C C.s0 (inputMeaning decodeCoal f)) ∧
      result.2 ≤ 807 + 5 * (n * k) + 52111 * inputNodeCount f * moveVolume C E :=
  ⟨runTimed_true_iff_models C OriginPipeline.unitPrices unitArrayPrices f E raw hlabels,
    runTimed_unit_linear C f E raw⟩

end Path2.LabelInputDecision
