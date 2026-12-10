import Path2.OriginDecision

/-! One construction and one solve-and-answer call, with both returned counters
charged. Input compilation, the supplied CGS listing and Boolean labeling, and
backend implementation of the explicitly priced primitives remain outside this
source counter. Unit prices retain the metadata accessor wrapper charges. -/
namespace Path2.OriginPipeline

open ATLExecutable ACGFiniteEnumeration ACGFiniteMoveVolume

structure Prices where
  construction : OriginEdgeTargets.Prices
  adjacency : IndexedAdjacency.Prices
  metadata : IndexedProgram.ArrayPrices
  copyCell : Nat
  predecessors : IndexedAdjacency.Prices
  degrees : IndexedAdjacency.Prices
  buckets : PriorityBuckets.Prices
  propagation : CounterPropagation.Prices
  labels : IndexedAdjacency.Prices
  initial : PositionDirectory.Prices

def unitPrices : Prices where
  construction := {
    preparation := {
      vertices := {
        base := { arrays := ⟨1, 1, 1⟩, support := ⟨1, 1, 1, 1, 1⟩, member := 1, moves := 1 }
        supportEq := 1
        atomEq := 1 }
      directory := ⟨1, 1, 1, 1⟩ }
    tag := 1
    moves := 1
    flip := 1
    combine := 1
    transition := 1 }
  adjacency := ⟨1, 1, 1⟩
  metadata := ⟨1, 1, 1⟩
  copyCell := 1
  predecessors := ⟨1, 1, 1⟩
  degrees := ⟨1, 1, 1⟩
  buckets := OriginPrioritySchedule.prices ⟨1, 1, 1⟩ 1
  propagation := OriginPropagation.prices ⟨1, 1, 1, 1, 1⟩ ⟨1, 1, 1⟩ 1 1
  labels := ⟨1, 1, 1⟩
  initial := ⟨1, 1, 1, 1⟩

def constructionConstant (c : Prices) : Nat :=
  50 + 2 * PositionDirectory.scanUnit c.construction.preparation.directory +
    2 * ParentOffsets.scanUnit c.construction.tag +
    2 * OriginIndexedEdges.edgeBudget c.construction + 2 * c.adjacency.initCell +
    4 * IndexedAdjacency.edgeUnit c.adjacency +
    OriginMetadata.extraConstant c.metadata c.copyCell +
    OriginSolverData.extraConstant c.predecessors c.degrees

def constructionCoefficient (c : Prices) : Nat :=
  2 * (c.construction.preparation.vertices.base.arrays.reserveCell +
    c.construction.preparation.vertices.base.arrays.push + 19) + 5 +
    4 * OriginAdjacency.blockBudget c.construction c.adjacency +
    OriginMetadata.extraCoefficient c.metadata c.copyCell + 2 * RankCap.scanUnit c.metadata +
    OriginSolverData.extraCoefficient c.predecessors c.degrees

def decisionConstant (c : Prices) : Nat :=
  14 + 2 * OriginLabelledSchedule.vertexUnit c.buckets c.propagation c.labels +
    4 * CounterPropagation.arcUnit c.propagation +
    6 * OriginPrioritySchedule.bucketUnit c.buckets c.propagation +
    c.initial.key + c.initial.read + c.labels.read + 14

def decisionCoefficient (c : Prices) : Nat :=
  92 * OriginLabelledSchedule.vertexUnit c.buckets c.propagation c.labels +
    440 * CounterPropagation.arcUnit c.propagation +
    2 * OriginPrioritySchedule.bucketUnit c.buckets c.propagation

def constant (c : Prices) : Nat := constructionConstant c + decisionConstant c + 1
def coefficient (c : Prices) : Nat := constructionCoefficient c + decisionCoefficient c

theorem unit_constructionConstant : constructionConstant unitPrices = 405 := rfl
theorem unit_constructionCoefficient : constructionCoefficient unitPrices = 35241 := rfl
theorem unit_decisionConstant : decisionConstant unitPrices = 395 := rfl
theorem unit_decisionCoefficient : decisionCoefficient unitPrices = 16806 := rfl
theorem unit_constant : constant unitPrices = 801 := rfl
theorem unit_coefficient : coefficient unitPrices = 52047 := rfl

variable {P Agt : Type} {n : Nat}
variable (C : CGS P Agt (Fin n)) (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt]

def runTimed (c : Prices) (E : Listing C) (letter : Fin n → P → Bool) : Bool × Nat :=
  let built := OriginSolverData.prepareTimed C p c.construction c.adjacency c.metadata
    c.copyCell c.predecessors c.degrees E letter
  let answer := OriginDecision.runTimed C p c.buckets c.propagation c.labels c.initial built.1
  (answer.1, built.2 + answer.2 + 1)

theorem runTimed_value (c : Prices) (E : Listing C) (letter : Fin n → P → Bool) :
    (runTimed C p c E letter).1 =
      (OriginDecision.runTimed C p c.buckets c.propagation c.labels c.initial
        (OriginSolverData.prepareTimed C p c.construction c.adjacency c.metadata c.copyCell
          c.predecessors c.degrees E letter).1).1 := rfl

theorem runTimed_cost (c : Prices) (E : Listing C) (letter : Fin n → P → Bool) :
    (runTimed C p c E letter).2 =
      (OriginSolverData.prepareTimed C p c.construction c.adjacency c.metadata c.copyCell
        c.predecessors c.degrees E letter).2 +
      (OriginDecision.runTimed C p c.buckets c.propagation c.labels c.initial
        (OriginSolverData.prepareTimed C p c.construction c.adjacency c.metadata c.copyCell
          c.predecessors c.degrees E letter).1).2 + 1 := rfl

theorem compiled_runTimed_true_iff_models (c : Prices) (f : Input P (CoalitionCode Agt))
    (E : Listing C) (letter : Fin n → P → Bool)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a) :
    (runTimed C (compileInput f) c E letter).1 = true ↔
      models C C.s0 (inputMeaning decodeCoal f) :=
  OriginDecision.prepared_runTimed_iff_models C c.construction c.adjacency c.metadata c.copyCell
    c.predecessors c.degrees c.buckets c.propagation c.labels c.initial f E letter hletter

theorem compiled_runTimed_false_iff_not_models (c : Prices) (f : Input P (CoalitionCode Agt))
    (E : Listing C) (letter : Fin n → P → Bool)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a) :
    (runTimed C (compileInput f) c E letter).1 = false ↔
      ¬ models C C.s0 (inputMeaning decodeCoal f) := by
  rw [← compiled_runTimed_true_iff_models C c f E letter hletter]
  cases (runTimed C (compileInput f) c E letter).1 <;> simp

theorem compiled_construction_linear (c : Prices) (f : Input P (CoalitionCode Agt))
    (E : Listing C) (letter : Fin n → P → Bool) :
    (OriginSolverData.prepareTimed C (compileInput f) c.construction c.adjacency c.metadata
      c.copyCell c.predecessors c.degrees E letter).2 ≤
        constructionConstant c + constructionCoefficient c * inputNodeCount f * moveVolume C E :=
  OriginSolverData.compiled_prepareTimed_linear C c.construction c.adjacency c.metadata
    c.copyCell c.predecessors c.degrees f E letter

theorem compiled_decision_linear (c : Prices) (f : Input P (CoalitionCode Agt))
    (E : Listing C) (letter : Fin n → P → Bool) :
    (OriginDecision.runTimed C (compileInput f) c.buckets c.propagation c.labels c.initial
      (OriginSolverData.prepareTimed C (compileInput f) c.construction c.adjacency c.metadata
        c.copyCell c.predecessors c.degrees E letter).1).2 ≤
      decisionConstant c + decisionCoefficient c * inputNodeCount f * moveVolume C E := by
  have h := OriginLabelledSchedule.compiled_runTimed_linear C c.construction c.adjacency c.metadata
    c.copyCell c.predecessors c.degrees c.buckets c.propagation c.labels f E letter
  rw [OriginDecision.runTimed_cost]
  unfold decisionConstant decisionCoefficient
  omega

theorem compiled_runTimed_linear (c : Prices) (f : Input P (CoalitionCode Agt))
    (E : Listing C) (letter : Fin n → P → Bool) :
    (runTimed C (compileInput f) c E letter).2 ≤
      constant c + coefficient c * inputNodeCount f * moveVolume C E := by
  have hb := compiled_construction_linear C c f E letter
  have hd := compiled_decision_linear C c f E letter
  rw [runTimed_cost]
  calc
    _ ≤ (constructionConstant c + constructionCoefficient c * inputNodeCount f * moveVolume C E) +
        (decisionConstant c + decisionCoefficient c * inputNodeCount f * moveVolume C E) + 1 :=
      Nat.add_le_add_right (Nat.add_le_add hb hd) 1
    _ = _ := by unfold constant coefficient; ring

theorem compiled_runTimed_unit_linear (f : Input P (CoalitionCode Agt))
    (E : Listing C) (letter : Fin n → P → Bool) :
    (runTimed C (compileInput f) unitPrices E letter).2 ≤
      801 + 52047 * inputNodeCount f * moveVolume C E := by
  simpa only [unit_constant, unit_coefficient] using compiled_runTimed_linear C unitPrices f E letter

theorem compiled_correct_cost (c : Prices) (f : Input P (CoalitionCode Agt))
    (E : Listing C) (letter : Fin n → P → Bool)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a) :
    let result := runTimed C (compileInput f) c E letter
    (result.1 = true ↔ models C C.s0 (inputMeaning decodeCoal f)) ∧
      result.2 ≤ constant c + coefficient c * inputNodeCount f * moveVolume C E :=
  ⟨compiled_runTimed_true_iff_models C c f E letter hletter, compiled_runTimed_linear C c f E letter⟩

theorem compiled_unit_correct_cost (f : Input P (CoalitionCode Agt))
    (E : Listing C) (letter : Fin n → P → Bool)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a) :
    let result := runTimed C (compileInput f) unitPrices E letter
    (result.1 = true ↔ models C C.s0 (inputMeaning decodeCoal f)) ∧
      result.2 ≤ 801 + 52047 * inputNodeCount f * moveVolume C E :=
  ⟨compiled_runTimed_true_iff_models C unitPrices f E letter hletter,
    compiled_runTimed_unit_linear C f E letter⟩

end Path2.OriginPipeline
