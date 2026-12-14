import ATLWeakGames.ConcreteSolverData
import ATLWeakGames.OriginDecision

/-!
# Solving the indexed game

The solver processes the prepared rows, predecessor lists and degrees under a descending
priority schedule. It reads the winner at the initial position from the resulting label
table.
-/
namespace ATLWeakGames.ConcreteDecision
open ATLExecutable CoalitionProfile ConcreteVertices

variable {P : Type} {a n : Nat} (C : CGS P (Fin a) (Fin n))
variable (p : Program P (Mask a))
variable {letter : Fin n → P → Bool}

def bucketCount (b : ConcreteSolverData.Bundle C p letter) : Nat := 2 * b.game.cap + 4

def colour (b : ConcreteSolverData.Bundle C p letter)
    (i : Fin b.game.values.graph.vertexCount) : Fin (bucketCount C p b) :=
  ⟨(ConcreteMetadata.read C p b.game.values i).colour, by
    have hh := ConcreteMetadata.read_priority_bound C p b.game.values i
    unfold bucketCount
    omega⟩

def owner (b : ConcreteSolverData.Bundle C p letter)
    (i : Fin b.game.values.graph.vertexCount) : Bool :=
  (ConcreteMetadata.read C p b.game.values i).owner

def scheduleTimed (g : PriorityBuckets.Prices) (b : ConcreteSolverData.Bundle C p letter) :
    List (Bool × List (Fin b.game.values.graph.vertexCount)) × Nat :=
  PrioritySchedule.prepareTimed g (colour C p b)

theorem scheduleTimed_refines (g : PriorityBuckets.Prices) (b :
    ConcreteSolverData.Bundle C p letter) :
    scheduleTimed C p g b =
      OriginPrioritySchedule.scheduleTimed C (MaskProgram.erased p) g
        (ConcreteSolverData.erasedBundle C p b) := rfl

def initTimed (q : WorkQueue.Prices) (b : ConcreteSolverData.Bundle C p letter) :
    CounterPropagation.State b.game.values.graph.vertexCount × Nat :=
  let x := WorkQueue.emptyTimed q b.game.values.graph.vertexCount
  (⟨x.1, b.data.degrees⟩, x.2 + 1)

def labelledTimed (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices)
    (l : IndexedAdjacency.Prices) (b : ConcreteSolverData.Bundle C p letter) :
    LabelledPropagation.State b.game.values.graph.vertexCount × Nat :=
  let qs := scheduleTimed C p g b
  let s := initTimed C p r.queue b
  let labels := PhaseLabels.emptyTimed l b.game.values.graph.vertexCount
  let t := LabelledAttractor.phasesTimed r l (owner C p b) b.data.predecessors b.bounded_ok
    qs.1 ⟨s.1, labels.1⟩
  (t.1, qs.2 + s.2 + labels.2 + t.2 + 3)

theorem labelledTimed_refines (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices)
    (l : IndexedAdjacency.Prices) (b : ConcreteSolverData.Bundle C p letter) :
    labelledTimed C p g r l b =
      OriginLabelledSchedule.runTimed C (MaskProgram.erased p) g r l
        (ConcreteSolverData.erasedBundle C p b) := rfl

/-- Every vertex receives a player label by the end of the schedule. -/
theorem labelledTimed_all_assigned (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices)
    (l : IndexedAdjacency.Prices) (b : ConcreteSolverData.Bundle C p letter)
    (i : Fin b.game.values.graph.vertexCount) :
    ∃ player, PhaseLabels.read (labelledTimed C p g r l b).1.labels i = some player :=
  OriginLabelledSchedule.runTimed_all_assigned C (MaskProgram.erased p) g r l
    (ConcreteSolverData.erasedBundle C p b) i

/-- Vertices labelled `true` form the winning region of Accept. -/
theorem label_true_iff_wins (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices)
    (l : IndexedAdjacency.Prices) (b : ConcreteSolverData.Bundle C p letter)
    (i : Fin b.game.values.graph.vertexCount) :
    PhaseLabels.read (labelledTimed C p g r l b).1.labels i = some true ↔
      WinningRegionAcc (ConstructedWeakGame.game C (MaskProgram.erased p)
        (ConcreteCapped.erasedBundle C p b.game)) i :=
  OriginWinning.label_true_iff_wins C (MaskProgram.erased p) g r l
    (ConcreteSolverData.erasedBundle C p b) i

/-- Vertices labelled `false` form the winning region of Reject. -/
theorem label_false_iff_wins (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices)
    (l : IndexedAdjacency.Prices) (b : ConcreteSolverData.Bundle C p letter)
    (i : Fin b.game.values.graph.vertexCount) :
    PhaseLabels.read (labelledTimed C p g r l b).1.labels i = some false ↔
      WinningRegionRej (ConstructedWeakGame.game C (MaskProgram.erased p)
        (ConcreteCapped.erasedBundle C p b.game)) i :=
  OriginWinning.label_false_iff_wins C (MaskProgram.erased p) g r l
    (ConcreteSolverData.erasedBundle C p b) i

def initial (b : ConcreteSolverData.Bundle C p letter) : Fin b.game.values.graph.vertexCount :=
  ⟨ConcreteDirectories.stateOffset C p b.game.values.graph.states (initialState p) C.s0, by
    rw [b.game.values.graph.count_ok]
    exact (ConcreteDirectories.stateOffset_spec C p b.game.values.graph.states
      (initialState p) C.s0).1⟩

theorem initial_refines (b : ConcreteSolverData.Bundle C p letter) :
    initial C p b = ConstructedWeakGame.initial C (MaskProgram.erased p)
      (ConcreteCapped.erasedBundle C p b.game) := rfl

def initialTimed (d : PositionDirectory.Prices) (b : ConcreteSolverData.Bundle C p letter) :
    Fin b.game.values.graph.vertexCount × Nat := (initial C p b, d.key + d.read + 9)

/-- Solve the prepared game and query the label of its initial vertex. -/
def runTimed (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices)
    (l : IndexedAdjacency.Prices) (d : PositionDirectory.Prices)
    (b : ConcreteSolverData.Bundle C p letter) : Bool × Nat :=
  let s := labelledTimed C p g r l b
  let i := initialTimed C p d b
  let q := PhaseLabels.queryTimed l s.1.labels i.1
  (q.1.getD false, s.2 + i.2 + q.2 + 4)

/-- The concrete and reference solvers return equal answers and equal operation counts. -/
theorem runTimed_refines (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices)
    (l : IndexedAdjacency.Prices) (d : PositionDirectory.Prices)
    (b : ConcreteSolverData.Bundle C p letter) :
    runTimed C p g r l d b =
      OriginDecision.runTimed C (MaskProgram.erased p) g r l d
        (ConcreteSolverData.erasedBundle C p b) := rfl

theorem compiled_runTimed_true_iff_models (g : PriorityBuckets.Prices) (r :
    CounterPropagation.Prices)
    (l : IndexedAdjacency.Prices) (d : PositionDirectory.Prices) (f : Input P (Mask a))
    (b : ConcreteSolverData.Bundle C (compileInput f) letter)
    (hletter : ∀ s x, letter s x = true ↔ C.labeling s x) :
    (runTimed C (compileInput f) g r l d b).1 = true ↔
      models C C.s0 (inputMeaning (fun mask => decodeCoal (maskCode mask)) f) := by
  have hh : ∀ (ep : Program P (CoalitionCode (Fin a))) (hp : ep = compileInput (MaskInput.mapped f))
      (eb : OriginSolverData.Bundle C ep (ConcreteModel.referenceListing C) letter),
      (OriginDecision.runTimed C ep g r l d eb).1 = true ↔
        models C C.s0 (inputMeaning (fun mask => decodeCoal (maskCode mask)) f) := by
    intro ep hp eb
    subst ep
    simpa only [MaskInput.mapped_meaning] using
      OriginDecision.compiled_runTimed_iff_models C g r l d (MaskInput.mapped f) eb hletter
  rw [runTimed_refines]
  exact hh _ (MaskProgram.compiled_erasure f) _

theorem compiled_runTimed_false_iff_not_models (g : PriorityBuckets.Prices) (r :
    CounterPropagation.Prices)
    (l : IndexedAdjacency.Prices) (d : PositionDirectory.Prices) (f : Input P (Mask a))
    (b : ConcreteSolverData.Bundle C (compileInput f) letter)
    (hletter : ∀ s x, letter s x = true ↔ C.labeling s x) :
    (runTimed C (compileInput f) g r l d b).1 = false ↔
      ¬ models C C.s0 (inputMeaning (fun mask => decodeCoal (maskCode mask)) f) := by
  rw [← compiled_runTimed_true_iff_models C g r l d f b hletter]
  cases (runTimed C (compileInput f) g r l d b).1 <;> simp

theorem runTimed_cost (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices)
    (l : IndexedAdjacency.Prices) (d : PositionDirectory.Prices)
    (b : ConcreteSolverData.Bundle C p letter) :
    (runTimed C p g r l d b).2 ≤ 28 + d.key + d.read + l.read +
      OriginLabelledSchedule.vertexUnit g r l * b.game.values.graph.vertexCount +
      CounterPropagation.arcUnit r * IndexedRowMass.mass b.data.predecessors +
      OriginPrioritySchedule.bucketUnit g r * bucketCount C p b := by
  have hc := OriginDecision.runTimed_cost C (MaskProgram.erased p) g r l d
    (ConcreteSolverData.erasedBundle C p b)
  have hl := OriginLabelledSchedule.runTimed_cost C (MaskProgram.erased p) g r l
    (ConcreteSolverData.erasedBundle C p b)
  change (runTimed C p g r l d b).2 =
    (labelledTimed C p g r l b).2 + d.key + d.read + l.read + 14 at hc
  change (labelledTimed C p g r l b).2 ≤ 14 +
    OriginLabelledSchedule.vertexUnit g r l * b.game.values.graph.vertexCount +
    CounterPropagation.arcUnit r * IndexedRowMass.mass b.data.predecessors +
    OriginPrioritySchedule.bucketUnit g r * bucketCount C p b at hl
  omega

def decisionConstant (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices)
    (l : IndexedAdjacency.Prices) (d : PositionDirectory.Prices) : Nat :=
  28 + d.key + d.read + l.read + 2 * OriginLabelledSchedule.vertexUnit g r l +
    4 * CounterPropagation.arcUnit r + 6 * OriginPrioritySchedule.bucketUnit g r

def decisionCoefficient (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices)
    (l : IndexedAdjacency.Prices) : Nat :=
  92 * OriginLabelledSchedule.vertexUnit g r l + 440 * CounterPropagation.arcUnit r +
    2 * OriginPrioritySchedule.bucketUnit g r

variable {raw : TransitionDirectory.Raw (Fin n) a n}
variable (h : TransitionDirectoryCGS.Represents C raw) (model : ConcreteModel.Table raw)
variable (c : IndexedProgram.ArrayPrices) (keyPrices : MixedRadix.Prices)
variable (equal : Nat) (d : PositionDirectory.Prices) (tagPrice : Nat)
variable (adj : IndexedAdjacency.Prices) (m : IndexedProgram.ArrayPrices) (copyCell : Nat)
variable (pred deg : IndexedAdjacency.Prices) (labels : Fin n → P → Bool × Nat)
variable (g : PriorityBuckets.Prices) (r : CounterPropagation.Prices)
variable (l : IndexedAdjacency.Prices) (initialPrices : PositionDirectory.Prices)

theorem compiled_runTimed_bound (f : Input P (Mask a)) :
    (runTimed C (compileInput f) g r l initialPrices
      (ConcreteSolverData.prepareTimed C (compileInput f) h model c keyPrices
        equal d tagPrice adj m copyCell pred deg labels).1).2 ≤
      decisionConstant g r l initialPrices + decisionCoefficient g r
        l * inputNodeCount f * volume C := by
  have hc := runTimed_cost C (compileInput f) g r l initialPrices
    (ConcreteSolverData.prepareTimed C (compileInput f) h model c keyPrices
      equal d tagPrice adj m copyCell pred deg labels).1
  rw [ConcreteSolverData.prepared_pred_mass] at hc
  rw [ConcreteSolverData.prepareTimed_game] at hc
  have hv := Nat.mul_le_mul_left (OriginLabelledSchedule.vertexUnit g r l)
    (ConcreteCapped.compiled_vertexCount_bound C h model c keyPrices equal d
      tagPrice adj m copyCell labels f)
  have he := Nat.mul_le_mul_left (CounterPropagation.arcUnit r)
    (ConcreteEdges.compiled_prepareTimed_length C h model f c keyPrices equal d tagPrice labels)
  have hb := ConcreteCapped.compiled_cap_bound C h model c keyPrices equal d
    tagPrice adj m copyCell labels f
  have hbc : bucketCount C (compileInput f)
      (ConcreteSolverData.prepareTimed C (compileInput f) h model c keyPrices
        equal d tagPrice adj m copyCell pred deg labels).1 ≤
      2 * inputNodeCount f + 6 := by
    change 2 * (ConcreteCapped.prepareTimed C (compileInput f) h model c
      keyPrices equal d tagPrice adj m copyCell labels).1.cap + 4 ≤ _
    omega
  have hbm := Nat.mul_le_mul_left (OriginPrioritySchedule.bucketUnit g r) hbc
  have ht := Nat.mul_le_mul_left (inputNodeCount f) (one_le_volume C)
  have hbt := Nat.mul_le_mul_left (2 * OriginPrioritySchedule.bucketUnit g r) ht
  simp only [Nat.mul_one] at hbt
  unfold decisionConstant decisionCoefficient
  nlinarith

def prepareAndRunTimed : Bool × Nat :=
  let b := ConcreteSolverData.prepareTimed C p h model c keyPrices equal d
    tagPrice adj m copyCell pred deg labels
  let answer := runTimed C p g r l initialPrices b.1
  (answer.1, b.2 + answer.2 + 1)

theorem prepared_true_iff_models (f : Input P (Mask a))
    (hletter : ∀ s x, (labels s x).1 = true ↔ C.labeling s x) :
    (prepareAndRunTimed C (compileInput f) h model c keyPrices equal d tagPrice
      adj m copyCell pred deg labels g r l initialPrices).1 = true ↔
      models C C.s0 (inputMeaning (fun mask => decodeCoal (maskCode mask)) f) := by
  change (runTimed C (compileInput f) g r l initialPrices
    (ConcreteSolverData.prepareTimed C (compileInput f) h model c keyPrices
      equal d tagPrice adj m copyCell pred deg labels).1).1 = true ↔ _
  exact compiled_runTimed_true_iff_models C g r l initialPrices f
    (ConcreteSolverData.prepareTimed C (compileInput f) h model c keyPrices
      equal d tagPrice adj m copyCell pred deg labels).1 hletter

theorem prepared_bound (f : Input P (Mask a)) (k : Nat) (hk : ∀ s x, (labels s x).2 ≤ k) :
    (prepareAndRunTimed C (compileInput f) h model c keyPrices equal d tagPrice
      adj m copyCell pred deg labels g r l initialPrices).2 ≤
      52 + 2 * (PositionDirectory.scanUnit d + ParentOffsets.scanUnit tagPrice) +
        2 * ConcreteEdges.edgeBudget a d + 2 * adj.initCell + 4 * IndexedAdjacency.edgeUnit adj +
        OriginMetadata.extraConstant m copyCell + OriginSolverData.extraConstant pred deg +
        decisionConstant g r l initialPrices +
        (2 * (c.reserveCell + c.push + 19) + 10 +
          4 * ConcreteAdjacency.blockBudget c keyPrices equal a k d tagPrice adj +
          OriginMetadata.extraCoefficient m copyCell + 2 * RankCap.scanUnit m +
          OriginSolverData.extraCoefficient pred deg + decisionCoefficient g
            r l) * inputNodeCount f * volume C := by
  have hp := ConcreteSolverData.compiled_prepareTimed_bound C h model c keyPrices
    equal d tagPrice adj m copyCell pred deg labels f k hk
  have hd := compiled_runTimed_bound C h model c keyPrices equal d tagPrice
    adj m copyCell pred deg labels g r l initialPrices f
  change (ConcreteSolverData.prepareTimed C (compileInput f) h model c keyPrices
    equal d tagPrice adj m copyCell pred deg labels).2 +
    (runTimed C (compileInput f) g r l initialPrices
      (ConcreteSolverData.prepareTimed C (compileInput f) h model c keyPrices
        equal d tagPrice adj m copyCell pred deg labels).1).2 + 1 ≤ _
  nlinarith

end ATLWeakGames.ConcreteDecision
