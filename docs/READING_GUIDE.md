# Reading the formal development

[Home](../README.md) · [Exact contract](MAIN_RESULT.md) ·
[Verification](VERIFY.md) · [Module map](MODULE_MAP.md)

The problem is to compile an ATL requirement into an ACG and, given a finite
concurrent game structure (CGS), decide whether that system satisfies the
requirement. A CGS records states, proposition labels and the effect of agents'
simultaneous action choices. ATL expresses what a coalition can guarantee
against all compatible choices of the remaining agents.

For example, `⟨⟨A⟩⟩(safe U done)` requires one strategy for coalition A that
reaches `done` on every compatible outcome, with `safe` holding at every earlier
state. The time of reaching `done` may depend on the outcome. Strategies use
histories of system states under perfect information; choosing one favourable
path would not establish the requirement.

The compiler represents the formula's obligations by an ACG independently of
the particular system. An automaton state is a logical obligation; a CGS state
is a situation of the system; a game vertex records a check or intermediate
choice needed to test an obligation on that system. The acceptance game turns
these checks into choices by Accept and Reject. A winning Accept strategy must
withstand every legal challenge.

The development proves that solving the resulting weak game yields the answer
to C, s₀ ⊨ φ and bounds the complete source counter. The
[complexity summary](../README.md#complexity-at-a-glance) separates object sizes,
solver work and the full input-to-answer bound. Acceptance of a supplied CGS
is a model-checking question; it does not decide whether some satisfying CGS
exists.

To understand the mathematics, follow the sections below. To inspect the final
API first, open [`ConcreteInputDecision.lean`](../Lean/ATLWeakGames/ConcreteInputDecision.lean),
locate `correct_cost`, and use the table in Section 7 to follow its supporting
layers. The [module map](MODULE_MAP.md) lists all modules and their direct imports.

## 1. Formula meaning and compilation

The imported CGS and ATL definitions, ACG runs and compilation theorems
are identified at the
[compiler dependency boundary](ARCHITECTURE.md#dependency-and-verification-boundaries).
`ATLCompilation.compile_correct` and `compile_accepts_iff` establish the two
directions between ATL satisfaction and compiled-automaton acceptance.

[`InputCompiler.lean`](../Lean/ATLWeakGames/InputCompiler.lean) supplies the counted
normalization and Program construction used here. A Program is an indexed
symbolic representation: its states and transition schemas express formula
obligations without enumerating every possible input valuation.
[`MaskProgram.lean`](../Lean/ATLWeakGames/MaskProgram.lean) connects concrete coalition
masks to the semantic Program. In particular, `prepareTimed_accepts_iff`
relates its ACG interpretation to the original formula meaning.

This semantic compilation result does not require the CGS state space to be
finite. Finiteness is needed for the terminating decision procedure described
below. The complete assumptions are listed in [MAIN_RESULT.md](MAIN_RESULT.md).

## 2. Acceptance as a weak-game objective

[`OriginArena.lean`](../Lean/ATLWeakGames/OriginArena.lean) defines the game positions
and legal local steps. Positions retain the origin information needed by the
construction. [`OriginGame.lean`](../Lean/ATLWeakGames/OriginGame.lean) relates this
game to the shared acceptance game; `origin_shared_win_iff` transports the
Accept winning condition in both directions. These semantic correspondences
explain why the new arena still answers the ACG acceptance question.

[`ProgramRank.lean`](../Lean/ATLWeakGames/ProgramRank.lean) and
[`OriginWeakGame.lean`](../Lean/ATLWeakGames/OriginWeakGame.lean) provide the additional
structure used by the solver. Priorities are bounded and nondecreasing along
legal edges, so a play's priority eventually stabilizes.
`origin_objective_iff_weak` proves that the Büchi objective is equivalent to
eventual even priority. Thus the later weak-game solver has the required
acceptance meaning; linearity is not asserted for arbitrary Büchi games.

## 3. From mathematical positions to stored arrays

The semantic arena does not by itself specify how to find a numerical endpoint
efficiently. The indexed construction generates canonical positions, assigns
consecutive identifiers, prepares direct state directories and auxiliary
parent offsets, and emits all indexed edges. It then builds outgoing arrays,
owner/priority metadata, a sufficient priority cap, predecessor arrays and
initial degrees. Edge occurrences retain their multiplicities.

The `Origin*` and `Indexed*` layers establish the reference construction and
its properties. The `Concrete*` layers retain concrete masks, move tuples and
prepared tables during execution. The correspondence proofs relate each stored
object to its reference representation.

For a focused route, read
[`ConcreteVertices`](../Lean/ATLWeakGames/ConcreteVertices.lean),
[`ConcreteDirectories`](../Lean/ATLWeakGames/ConcreteDirectories.lean),
[`ConcreteEdges`](../Lean/ATLWeakGames/ConcreteEdges.lean),
[`ConcreteMetadata`](../Lean/ATLWeakGames/ConcreteMetadata.lean), and
[`ConcreteSolverData`](../Lean/ATLWeakGames/ConcreteSolverData.lean).
For the semantic bridge on the indexed graph, read
[`ConstructedWeakGame`](../Lean/ATLWeakGames/ConstructedWeakGame.lean), especially
`initial_win_iff_accepts`. The module map supplies the intermediate dependencies.

## 4. Solving and justifying progress

[`WorkQueue`](../Lean/ATLWeakGames/WorkQueue.lean) and
[`CounterPropagation`](../Lean/ATLWeakGames/CounterPropagation.lean) implement queue
propagation with residual counters. The attractor layers prove what the
computed marked sets mean. Relative attractors account for the active portion
of the game after previously solved regions have been removed.

The solver schedules priorities in descending order and retains the queue and
counters across phases. [`PropagationAmortized`](../Lean/ATLWeakGames/PropagationAmortized.lean)
provides a work potential whose decrease controls aggregate processing.
[`PrioritySchedule`](../Lean/ATLWeakGames/PrioritySchedule.lean) and
[`LabelledAttractor`](../Lean/ATLWeakGames/LabelledAttractor.lean) connect that accounting
to the generated schedule and stored player labels.

Correct winning labels also require a progress argument.
[`RelativeAttractorRanks`](../Lean/ATLWeakGames/RelativeAttractorRanks.lean),
[`RelativeProgress`](../Lean/ATLWeakGames/RelativeProgress.lean), and
[`LabelledWinning`](../Lean/ATLWeakGames/LabelledWinning.lean) establish the finite-rank
and strategy arguments used to classify both players' regions. In
[`ConcreteDecision`](../Lean/ATLWeakGames/ConcreteDecision.lean),
`labelledTimed_all_assigned`, `label_true_iff_wins` and `label_false_iff_wins`
give the final table's meaning. Winning strategies and proof ranks are logical
witnesses; the executable decision does not produce a strategy object.

## 5. The complete input-to-answer entry

Earlier interfaces accept a prepared model or operations with declared costs.
The final [`ConcreteInputDecision`](../Lean/ATLWeakGames/ConcreteInputDecision.lean)
entry includes formula, model and label preparation internally. It calls
[`InputCompiler`](../Lean/ATLWeakGames/InputCompiler.lean),
[`ConcreteModel`](../Lean/ATLWeakGames/ConcreteModel.lean), and
[`DenseInputTable`](../Lean/ATLWeakGames/DenseInputTable.lean) once each, then reuses
their returned data in construction and solving.

The inputs are typed formula syntax with coalition masks, state-ordered explicit
transition data, and dense Boolean label cells. Representation premises link
those data to the mathematical CGS and its labels. They certify representation
agreement, not satisfaction of the input formula. The API does not parse a
textual formula or validate an arbitrary external file.

`runTimed_true_iff_models` and `runTimed_false_iff_not_models` identify both
Boolean outcomes. `correct_cost` combines correctness with a bound on the
counter returned by that same execution. This is the appropriate starting
point for citing the complete result.

## 6. Reading the cost result

| Quantity | Meaning |
| --- | --- |
| N | Nodes in the coded input formula |
| T | Explicit joint-transition cells, counting profiles separately even when they share a successor |
| L | Dense Boolean label cells |
| a | Agents |

For fixed a and the declared primitive prices, `runTimed_uniform` gives a
uniform bound of the form `K(a,c) * (1 + L + N*T)`. The coefficient is independent
of formula and model sizes. The [exact result](MAIN_RESULT.md#parameters-and-explicit-bound)
also gives the unit-price polynomial and separates model preparation from
formula-dependent work. That separation makes the factor 2^a in coalition-cache
preparation explicit.

The O(NT) specialization requires the label contribution to be absorbed under
the chosen input-size conventions. O(L + NT) is the general bound advertised by
this repository. These statements concern the instrumented source counter;
they do not establish physical running time, allocation behaviour or bit cost.

## 7. A short theorem route

All declarations in this table have the prefix `ATLWeakGames.`. The linked source
contains the authoritative statement and hypotheses.

| Link in the argument | Declaration | Source |
| --- | --- | --- |
| Formula to ACG meaning | `MaskProgram.prepareTimed_accepts_iff` | [MaskProgram](../Lean/ATLWeakGames/MaskProgram.lean) |
| Origin game to shared acceptance game | `OriginGame.origin_shared_win_iff` | [OriginGame](../Lean/ATLWeakGames/OriginGame.lean) |
| Büchi to weak objective | `OriginWeakGame.origin_objective_iff_weak` | [OriginWeakGame](../Lean/ATLWeakGames/OriginWeakGame.lean) |
| Indexed initial vertex to acceptance | `ConstructedWeakGame.initial_win_iff_accepts` | [ConstructedWeakGame](../Lean/ATLWeakGames/ConstructedWeakGame.lean) |
| Stored edges to the reference construction | `ConcreteEdges.prepareTimed_correspondence` | [ConcreteEdges](../Lean/ATLWeakGames/ConcreteEdges.lean) |
| Concrete solver to its checked reference | `ConcreteDecision.runTimed_refines` | [ConcreteDecision](../Lean/ATLWeakGames/ConcreteDecision.lean) |
| Complete input to correct answer and cost | `ConcreteInputDecision.correct_cost` | [ConcreteInputDecision](../Lean/ATLWeakGames/ConcreteInputDecision.lean) |
| Unit-price bound for the same result | `ConcreteInputDecision.unit_correct_cost` | [ConcreteInputDecision](../Lean/ATLWeakGames/ConcreteInputDecision.lean) |

The [machine-readable claim map](MAIN_RESULT_CLAIMS.json) provides a larger
selection of supporting declarations. The [verification guide](VERIFY.md)
explains how to check the sources and inspect their axiom dependencies.
