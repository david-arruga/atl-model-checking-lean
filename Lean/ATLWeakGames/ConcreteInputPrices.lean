import ATLWeakGames.ConcreteDecision
import ATLWeakGames.OriginPipeline

/-!
# Operation prices for the finite decision procedure

The coefficients separate fixed overhead, label preparation and work proportional to formula
size and transition volume. Model preparation uses the unit prices of `ConcreteModel`.
-/
namespace ATLWeakGames.ConcreteInputPrices

structure Prices where
  program : IndexedProgram.ArrayPrices
  keys : MixedRadix.Prices
  equal : Nat
  directory : PositionDirectory.Prices
  tag : Nat
  adjacency : IndexedAdjacency.Prices
  metadata : IndexedProgram.ArrayPrices
  copyCell : Nat
  predecessors : IndexedAdjacency.Prices
  degrees : IndexedAdjacency.Prices
  inputLabels : IndexedProgram.ArrayPrices
  buckets : PriorityBuckets.Prices
  propagation : CounterPropagation.Prices
  labels : IndexedAdjacency.Prices
  initial : PositionDirectory.Prices

def modelCoefficient (a : Nat) : Nat := 43 + 21 * a + (51 + 32 * a) * 2 ^ a

def labelCoefficient (c : Prices) : Nat := c.inputLabels.reserveCell + c.inputLabels.push + 3

def preparedConstant (c : Prices) (a : Nat) : Nat :=
  52 + 2 * (PositionDirectory.scanUnit c.directory + ParentOffsets.scanUnit c.tag) +
    2 * ConcreteEdges.edgeBudget a c.directory + 2 * c.adjacency.initCell +
    4 * IndexedAdjacency.edgeUnit c.adjacency + OriginMetadata.extraConstant c.metadata c.copyCell +
    OriginSolverData.extraConstant c.predecessors c.degrees +
    ConcreteDecision.decisionConstant c.buckets c.propagation c.labels c.initial

def preparedCoefficient (c : Prices) (a : Nat) : Nat :=
  2 * (c.program.reserveCell + c.program.push + 19) + 10 +
    4 * ConcreteAdjacency.blockBudget c.program c.keys c.equal a
      (c.inputLabels.read + 3) c.directory c.tag c.adjacency +
    OriginMetadata.extraCoefficient c.metadata c.copyCell + 2 * RankCap.scanUnit c.metadata +
    OriginSolverData.extraCoefficient c.predecessors c.degrees +
    ConcreteDecision.decisionCoefficient c.buckets c.propagation c.labels

def constant (c : Prices) (a : Nat) : Nat := preparedConstant c a + 15

def coefficient (c : Prices) (a : Nat) : Nat :=
  preparedCoefficient c a + modelCoefficient a + 4

/-- A uniform factor for fixed primitive prices and agent count, independent of formula and
model sizes. -/
def linearFactor (c : Prices) (a : Nat) : Nat :=
  constant c a + labelCoefficient c + coefficient c a

def unitPrices : Prices where
  program := ⟨1, 1, 1⟩
  keys := MixedRadix.unitPrices
  equal := 1
  directory := ⟨1, 1, 1, 1⟩
  tag := 1
  adjacency := ⟨1, 1, 1⟩
  metadata := ⟨1, 1, 1⟩
  copyCell := 1
  predecessors := ⟨1, 1, 1⟩
  degrees := ⟨1, 1, 1⟩
  inputLabels := ⟨1, 1, 1⟩
  buckets := OriginPipeline.unitPrices.buckets
  propagation := OriginPipeline.unitPrices.propagation
  labels := ⟨1, 1, 1⟩
  initial := ⟨1, 1, 1, 1⟩

theorem unit_labelCoefficient : labelCoefficient unitPrices = 5 := rfl

theorem unit_preparedConstant (a : Nat) :
    preparedConstant unitPrices a = 836 + 64 * a + 14 * a * a := by
  change 52 + 2 * (8 + 21) + 2 * (41 + 32 * a + 7 * a * a + 10 + 20) +
    2 * 1 + 4 * 10 + 67 + 80 + 395 = _
  ring

theorem unit_preparedCoefficient (a : Nat) :
    preparedCoefficient unitPrices a = 64492 + 13952 * a + 1540 * a * a := by
  change 2 * (1 + 1 + 19) + 10 +
    4 * (((((2 * 1 + 1156 + 10 * a + (1 + 3) +
      134 * (12 + 2 * (1 + 1 + 4) * a + 1)) + 547 + 110 * a) +
      211 + 1 + 23 * (8 + 21)) + 69 +
      55 * (41 + 32 * a + 7 * a * a + 10 + 20)) + 23 * (1 + 3) + 110 * 10) +
    2808 + 2 * 9 + 6824 + 16806 = _
  ring

theorem unit_constant (a : Nat) :
    constant unitPrices a = 851 + 64 * a + 14 * a * a := by
  rw [constant, unit_preparedConstant]
  ring

theorem unit_coefficient (a : Nat) :
    coefficient unitPrices a =
      64539 + 13973 * a + 1540 * a * a + (51 + 32 * a) * 2 ^ a := by
  rw [coefficient, unit_preparedCoefficient, modelCoefficient]
  ring

end ATLWeakGames.ConcreteInputPrices
