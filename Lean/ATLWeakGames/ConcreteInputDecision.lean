import ATLWeakGames.ConcreteInputPrices
import ATLWeakGames.DenseInputTable
import ATLWeakGames.InputCompiler

/-!
# Finite ATL model checking

The decision procedure compiles the input, prepares transition rows and labels, then builds
and solves the game. Representation hypotheses connect the supplied tables to the CGS. The
operation bound starts from typed inputs and excludes external parsing.
-/
namespace ATLWeakGames.ConcreteInputDecision
open ATLExecutable CoalitionProfile ConcreteInputPrices

variable {a n k : Nat} (C : CGS (Fin k) (Fin a) (Fin n))
variable (c : Prices) (raw : TransitionDirectory.Raw (Fin n) a n)
variable (h : TransitionDirectoryCGS.Represents C raw)
variable (cells : DenseInputTable.Raw Bool n k)

/-- Solve with the prepared model and labels, charging the full cost of each dense lookup. -/
def preparedTimed (p : Program (Fin k) (Mask a))
    (model : ConcreteModel.Table raw) (labels : DenseInputTable.Table cells) : Bool × Nat :=
  ConcreteDecision.prepareAndRunTimed C p h model c.program c.keys c.equal c.directory
    c.tag c.adjacency c.metadata c.copyCell c.predecessors c.degrees
    (DenseInputTable.queryTimed c.inputLabels labels) c.buckets c.propagation c.labels c.initial

theorem prepared_true_iff_models (f : Input (Fin k) (Mask a))
    (model : ConcreteModel.Table raw) (labels : DenseInputTable.Table cells)
    (hlabels : ∀ s x, cells.read s x = true ↔ C.labeling s x) :
    (preparedTimed C c raw h cells (compileInput f) model labels).1 = true ↔
      models C C.s0 (inputMeaning (fun mask => decodeCoal (maskCode mask)) f) := by
  apply ConcreteDecision.prepared_true_iff_models C h model c.program c.keys c.equal
    c.directory c.tag c.adjacency c.metadata c.copyCell c.predecessors c.degrees
    (DenseInputTable.queryTimed c.inputLabels labels) c.buckets c.propagation c.labels c.initial f
  intro s x
  rw [DenseInputTable.queryTimed_value]
  exact hlabels s x

theorem prepared_bound (f : Input (Fin k) (Mask a))
    (model : ConcreteModel.Table raw) (labels : DenseInputTable.Table cells) :
    (preparedTimed C c raw h cells (compileInput f) model labels).2 ≤
      preparedConstant c a + preparedCoefficient c a * inputNodeCount
        f * ConcreteVertices.volume C := by
  exact ConcreteDecision.prepared_bound C h model c.program c.keys c.equal c.directory
    c.tag c.adjacency c.metadata c.copyCell c.predecessors c.degrees
    (DenseInputTable.queryTimed c.inputLabels labels) c.buckets c.propagation c.labels c.initial
    f (c.inputLabels.read + 3) (fun _ _ => Nat.le_refl _)

/-- Decide the formula at the initial CGS state. The counter includes compilation, model and
label preparation, game construction and solving. -/
def runTimed (f : Input (Fin k) (Mask a)) : Bool × Nat :=
  let compiled := InputCompiler.compileTimed f
  let model := ConcreteModel.prepareTimed raw
  let labels := DenseInputTable.prepareTimed c.inputLabels cells
  let answer := preparedTimed C c raw h cells compiled.1 model.1 labels.1
  (answer.1, compiled.2 + model.2 + labels.2 + answer.2 + 4)

theorem runTimed_value (f : Input (Fin k) (Mask a)) :
    (runTimed C c raw h cells f).1 =
      (preparedTimed C c raw h cells (compileInput f) (ConcreteModel.prepareTimed raw).1
        (DenseInputTable.prepareTimed c.inputLabels cells).1).1 := by
  simp only [runTimed, InputCompiler.compileTimed_value]

theorem runTimed_cost (f : Input (Fin k) (Mask a)) :
    (runTimed C c raw h cells f).2 = (InputCompiler.compileTimed f).2 +
      (ConcreteModel.prepareTimed raw).2 + (DenseInputTable.prepareTimed c.inputLabels cells).2 +
      (preparedTimed C c raw h cells (compileInput f) (ConcreteModel.prepareTimed raw).1
        (DenseInputTable.prepareTimed c.inputLabels cells).1).2 + 4 := by
  simp only [runTimed, InputCompiler.compileTimed_value]

/-- With matching labels, `true` is equivalent to truth of the decoded input at `C.s0`. -/
theorem runTimed_true_iff_models (f : Input (Fin k) (Mask a))
    (hlabels : ∀ s x, cells.read s x = true ↔ C.labeling s x) :
    (runTimed C c raw h cells f).1 = true ↔
      models C C.s0 (inputMeaning (fun mask => decodeCoal (maskCode mask)) f) := by
  rw [runTimed_value]
  exact prepared_true_iff_models C c raw h cells f (ConcreteModel.prepareTimed raw).1
    (DenseInputTable.prepareTimed c.inputLabels cells).1 hlabels

/-- With matching labels, `false` is equivalent to failure of the decoded input at `C.s0`. -/
theorem runTimed_false_iff_not_models (f : Input (Fin k) (Mask a))
    (hlabels : ∀ s x, cells.read s x = true ↔ C.labeling s x) :
    (runTimed C c raw h cells f).1 = false ↔
      ¬ models C C.s0 (inputMeaning (fun mask => decodeCoal (maskCode mask)) f) := by
  rw [← runTimed_true_iff_models C c raw h cells f hlabels]
  cases (runTimed C c raw h cells f).1 <;> simp

/-- Separate formula compilation, model preparation, dense label preparation and the work
proportional to formula size times transition volume. -/
theorem runTimed_cost_separated (f : Input (Fin k) (Mask a)) :
    (runTimed C c raw h cells f).2 ≤ constant c a + labelCoefficient c * (n * k) +
      4 * inputNodeCount f + modelCoefficient a * ConcreteVertices.volume C +
      preparedCoefficient c a * inputNodeCount f * ConcreteVertices.volume C := by
  have hf := InputCompiler.compileTimed_linear f
  have hm := ConcreteModel.prepareTimed_bound C h (ConcreteModel.referenceListing C)
  change (ConcreteModel.prepareTimed raw).2 ≤
    7 + modelCoefficient a * ConcreteVertices.volume C at hm
  have hl := DenseInputTable.prepareTimed_cost c.inputLabels cells
  change (DenseInputTable.prepareTimed c.inputLabels cells).2 =
    3 + labelCoefficient c * (n * k) at hl
  have hd := prepared_bound C c raw h cells f (ConcreteModel.prepareTimed raw).1
    (DenseInputTable.prepareTimed c.inputLabels cells).1
  rw [runTimed_cost]
  unfold constant
  omega

theorem runTimed_linear (f : Input (Fin k) (Mask a)) :
    (runTimed C c raw h cells f).2 ≤ constant c a + labelCoefficient c * (n * k) +
      coefficient c a * inputNodeCount f * ConcreteVertices.volume C := by
  have hs := runTimed_cost_separated C c raw h cells f
  have hn := Nat.mul_le_mul_left (inputNodeCount f) (ConcreteVertices.one_le_volume C)
  have ht := Nat.mul_le_mul_right (ConcreteVertices.volume C) (inputNodeCount_pos f)
  simp only [Nat.mul_one, Nat.one_mul] at hn ht
  have h4 := Nat.mul_le_mul_left 4 hn
  have hm := Nat.mul_le_mul_left (modelCoefficient a) ht
  unfold coefficient
  nlinarith

include h in
theorem volume_eq_input_mass : ConcreteVertices.volume C = TransitionDirectory.mass raw.rows := by
  exact (TransitionDirectoryCGS.mass_eq_dense_sum C h).symm

/-- Bound the counter by the formula size and the numbers of transition and label cells. -/
theorem runTimed_input_linear (f : Input (Fin k) (Mask a)) :
    (runTimed C c raw h cells f).2 ≤ constant c a + labelCoefficient c * cells.cells.length +
      coefficient c a * inputNodeCount f * TransitionDirectory.mass raw.rows := by
  rw [cells.length_ok, ← volume_eq_input_mass C raw h]
  exact runTimed_linear C c raw h cells f

/-- For fixed primitive prices and agent count, one coefficient bounds all inputs in terms of
label cells, formula nodes and transition cells. -/
theorem runTimed_uniform (f : Input (Fin k) (Mask a)) :
    (runTimed C c raw h cells f).2 ≤ linearFactor c a *
      (1 + cells.cells.length + inputNodeCount f * TransitionDirectory.mass raw.rows) := by
  have hb := runTimed_input_linear C c raw h cells f
  have hl : labelCoefficient c ≤ linearFactor c a := by unfold linearFactor; omega
  have hc : coefficient c a ≤ linearFactor c a := by unfold linearFactor; omega
  have hk : constant c a ≤ linearFactor c a := by unfold linearFactor; omega
  have hll := Nat.mul_le_mul_right cells.cells.length hl
  have hcc := Nat.mul_le_mul_right (inputNodeCount f * TransitionDirectory.mass raw.rows) hc
  nlinarith

/-- The same execution returns a correct Boolean and a counter bounded in terms of the
supplied input sizes. -/
theorem correct_cost (f : Input (Fin k) (Mask a))
    (hlabels : ∀ s x, cells.read s x = true ↔ C.labeling s x) :
    let result := runTimed C c raw h cells f
    (result.1 = true ↔ models C C.s0 (inputMeaning (fun mask => decodeCoal (maskCode mask)) f)) ∧
      result.2 ≤ constant c a + labelCoefficient c * cells.cells.length +
        coefficient c a * inputNodeCount f * TransitionDirectory.mass raw.rows :=
  ⟨runTimed_true_iff_models C c raw h cells f hlabels, runTimed_input_linear C c raw h cells f⟩

/-- Explicit coefficients for the complete decision procedure under the unit-price
convention. -/
theorem unit_correct_cost (f : Input (Fin k) (Mask a))
    (hlabels : ∀ s x, cells.read s x = true ↔ C.labeling s x) :
    let result := runTimed C unitPrices raw h cells f
    (result.1 = true ↔ models C C.s0 (inputMeaning (fun mask => decodeCoal (maskCode mask)) f)) ∧
      result.2 ≤ 851 + 64 * a + 14 * a * a + 5 * cells.cells.length +
        (64539 + 13973 * a + 1540 * a * a + (51 + 32 * a) * 2 ^ a) *
          inputNodeCount f * TransitionDirectory.mass raw.rows := by
  simpa only [unit_constant, unit_labelCoefficient, unit_coefficient] using
    correct_cost C unitPrices raw h cells f hlabels

end ATLWeakGames.ConcreteInputDecision
