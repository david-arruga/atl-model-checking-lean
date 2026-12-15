# From an ATL formula to a winning label

[Home](../README.md) · [Theorem route](#7-a-short-theorem-route) · [Exact results](MAIN_RESULT.md) · [Module map](MODULE_MAP.md) · [Verification](VERIFY.md)

Start with the example to see what the two players decide. For a proof review,
open [the final theorem](../Lean/ATLWeakGames/ConcreteInputDecision.lean#L145-L151)
and use the [theorem route](#7-a-short-theorem-route) to follow its dependencies.

## Worked example

A controller and an environment choose actions simultaneously. Can the
controller alone force completion while maintaining safety up to that point?

$$
\langle\langle A\rangle\rangle(\mathrm{safe}\ U\ \mathrm{done})
$$

Here $A$ consists of the controller. The initial state `waiting` satisfies
`safe` alone. The state `finished` satisfies `done` alone. At `waiting` the
controller chooses a row and the environment chooses a column. Each cell gives
the successor state.

| Controller at `waiting` | Environment allows | Environment blocks |
| --- | --- | --- |
| Try | `finished` | `waiting` |
| Commit | `finished` | `finished` |

At `finished` each agent has one idle action and the system stays there.

**The answer is true.** Choosing Commit guarantees `finished` in one step
against either action. The [semantics of until](../vendor/ATL_LEAN/Lean/ATL.lean#L305-L310)
requires `safe` at every earlier state, so `finished` need not satisfy it.
In general, one strategy must work on every compatible outcome, but the
completion time may depend on the outcome. Strategies observe the full
[history of states](../vendor/ATL_LEAN/Lean/CGS.lean#L180-L182).

### How the game reaches that answer

1. **Accept chooses a way to meet the obligation.** The
   [positive until rule](../Lean/ATLWeakGames/MaskEmission.lean#L29) offers
   `done` now, or `safe` now together with a strategic continuation of the
   same obligation. At `waiting`, Accept chooses the second option.
2. **Reject chooses a challenge.** If Reject challenges `safe`, Accept wins
   immediately because `waiting` satisfies it. For the continuation, Accept
   chooses Commit and Reject can
   choose either response. Both lead to the same obligation at `finished`.
3. **Accept discharges the obligation.** At `finished`, Accept chooses
   `done`. The solver therefore labels the initial vertex for Accept.
   The [initial lookup](../Lean/ATLWeakGames/ConcreteDecision.lean#L104-L110)
   returns `true`.

**Change one cell.** Let Commit against a blocking move lead back to `waiting`.
The environment can now block on every round. A path to `finished` still
exists, but the controller cannot force it. Repeating the positive until
obligation forever loses for Accept under the [acceptance rule](../Lean/ATLWeakGames/CompilerColouring.lean#L15-L17).
The initial label changes to Reject and the answer becomes `false`.

**What changes in the cost bound?** Both models have $N=3$ formula nodes,
$T=4+1=5$ joint-transition cells and $L=2\cdot 2=4$ Boolean label cells.
The [uniform bound](MAIN_RESULT.md#parameters-and-explicit-bound) is the same
for both. Their exact counters need not be equal. This is a hand calculation
of the semantics and input sizes. The general theorems below cover typed
representations satisfying the input contract.

## 1. Formula meaning and compilation

The [bundled compiler](ARCHITECTURE.md#dependency-and-verification-boundaries)
constructs an automaton over concurrent game structures (ACG) from the formula
alone. Under its thesis assumptions,
[`compile_correct`](../vendor/ATL_LEAN/Lean/ATLCompilation.lean#L3153-L3164)
relates accepting runs to satisfaction at each state and
[`compile_accepts_iff`](../vendor/ATL_LEAN/Lean/ATLCompilation.lean#L3208-L3211)
states the acceptance-game equivalence at the initial state.

The decision procedure uses [typed syntax](../vendor/ATL_LEAN/Lean/ATLExecutable.lean#L1313-L1332)
and a [symbolic program](../Lean/ATLWeakGames/InputCompiler.lean#L17-L28).
A program state identifies a formula obligation. A CGS state describes the
system. A game position can pair the two or record an intermediate choice.
[`MaskProgram.prepareTimed_accepts_iff`](../Lean/ATLWeakGames/MaskProgram.lean#L78) identifies the meaning of the program
with concrete coalition masks. This semantic step allows infinite state spaces.
The decision procedure below takes a finite CGS.

## 2. Acceptance as a weak-game objective

The [arena](../Lean/ATLWeakGames/OriginArena.lean#L25-L53) retains the
originating obligation while the players choose a support, challenge an atom
and select moves. A support is a minimal set of transition atoms sufficient
to satisfy the current transition. [`OriginGame.origin_shared_win_iff`](../Lean/ATLWeakGames/OriginGame.lean#L436)
shows that forgetting the extra origin information preserves and reflects
winning for Accept.

Why keep it? The [rank argument](../Lean/ATLWeakGames/ProgramRank.lean#L85)
distinguishes descent to a subformula from a strategic continuation of the
same obligation. This gives
[nondecreasing priorities](../Lean/ATLWeakGames/OriginWeakGame.lean#L35-L40).
A [bound on the ranks](../Lean/ATLWeakGames/ProgramRank.lean#L152) ensures
that the priorities stabilize along every legal play.

Büchi acceptance requires infinitely many visits to marked positions. A
[bounded-distance argument](../Lean/ATLWeakGames/OriginArena.lean#L251)
relates the marks of intermediate positions to visits in the original game.
[`OriginWeakGame.origin_objective_iff_weak`](../Lean/ATLWeakGames/OriginWeakGame.lean#L54) then identifies acceptance with
stabilization at an even priority. This property is specific to the construction.

## 3. From mathematical positions to stored arrays

The reference construction specifies the positions and their legal successors.
The concrete construction retains masks, move tuples and prepared tables.
Their correspondence lets the solver work with integer identifiers.

| Question | Lean evidence |
| --- | --- |
| Can a position occur twice? | [`ConcreteVertices.verticesTimed_nodup`](../Lean/ATLWeakGames/ConcreteVertices.lean#L251) |
| Where does a configuration occur? | [`ConcreteDirectories.stateOffset_spec`](../Lean/ATLWeakGames/ConcreteDirectories.lean#L130) |
| Are the emitted edges precisely the legal ones? | [`ConcreteEdges.prepareTimed_correspondence`](../Lean/ATLWeakGames/ConcreteEdges.lean#L235) |
| Does every vertex have a successor? | [`ConcreteAdjacency.prepareTimed_total`](../Lean/ATLWeakGames/ConcreteAdjacency.lean#L107) |
| Do priorities respect stored edges? | [`ConcreteMetadata.prepareTimed_nondecreasing`](../Lean/ATLWeakGames/ConcreteMetadata.lean#L214) |
| Does taking predecessors preserve the number of edge occurrences? | [`ConcreteSolverData.prepared_pred_mass`](../Lean/ATLWeakGames/ConcreteSolverData.lean#L76) |

Distinct responses can lead to the same successor, as in the Commit row.
For membership, one occurrence suffices. For residual degrees and
work accounting, every occurrence counts.

## 4. Solving and justifying progress

The solver [groups vertices by priority](../Lean/ATLWeakGames/PrioritySchedule.lean#L44-L52)
and processes the groups in descending order. Within a phase, a player attracts
vertices from which it can force a visit to the current target in the remaining
game. The [relative attractor](../Lean/ATLWeakGames/RelativeAttractor.lean#L13-L20)
specifies that region independently of the queue.

A [predecessor visit](../Lean/ATLWeakGames/CounterPropagation.lean#L29-L36)
decrements the remaining degree. For the player of the phase, one favourable
successor suffices. For the opponent, all remaining options must be exhausted.
The [queue](../Lean/ATLWeakGames/WorkQueue.lean#L42-L56) prevents repeated
insertion. Its cursor and the remaining degrees persist across phases.

Two different arguments explain why this works.

- **Winning.** [Attractor ranks](../Lean/ATLWeakGames/RelativeAttractorRanks.lean#L107)
  decrease along the relevant strategy until a target is
  [reached](../Lean/ATLWeakGames/RelativeProgress.lean#L71).
  [`LabelledWinning.phases_winning`](../Lean/ATLWeakGames/LabelledWinning.lean#L46) combines the phases.
  [Every vertex receives a label](../Lean/ATLWeakGames/ConcreteDecision.lean#L63-L88)
  characterizing its winning player.
- **Cost.** The [potential](../Lean/ATLWeakGames/PropagationAmortized.lean#L14-L22)
  counts work left on vertices and predecessor occurrences.
  [`PropagationAmortized.runTimed_potential`](../Lean/ATLWeakGames/PropagationAmortized.lean#L47) bounds a call by the decrease
  in this potential plus a fixed overhead. Summing across levels avoids
  charging a full traversal at every priority.

## 5. The complete input-to-answer entry

[`ConcreteInputDecision.runTimed`](../Lean/ATLWeakGames/ConcreteInputDecision.lean#L51-L56)
calls the [compiler](../Lean/ATLWeakGames/InputCompiler.lean#L17),
[model preparation](../Lean/ATLWeakGames/ConcreteModel.lean#L23) and
[label preparation](../Lean/ATLWeakGames/DenseInputTable.lean#L63) once each.
It passes their results to [construction and solving](../Lean/ATLWeakGames/ConcreteDecision.lean#L218).
The [input premises](MAIN_RESULT.md#quantified-input-contract) identify the
meaning of the supplied tables. They leave the winning region to be computed.

[`ConcreteInputDecision.runTimed_true_iff_models`](../Lean/ATLWeakGames/ConcreteInputDecision.lean#L72) and
[`ConcreteInputDecision.runTimed_false_iff_not_models`](../Lean/ATLWeakGames/ConcreteInputDecision.lean#L81) identify the two
possible answers. [`ConcreteInputDecision.correct_cost`](../Lean/ATLWeakGames/ConcreteInputDecision.lean#L145) pairs the semantic
result with the bound on the counter of that execution.

## 6. Reading the cost result

[`ConcreteInputDecision.runTimed_cost_separated`](../Lean/ATLWeakGames/ConcreteInputDecision.lean#L90) separates formula, model,
label and game costs. [`ConcreteInputDecision.runTimed_uniform`](../Lean/ATLWeakGames/ConcreteInputDecision.lean#L132) gives the
uniform coefficient for a fixed number of agents and fixed primitive prices.
The [cost analysis](MAIN_RESULT.md#when-the-label-term-matters) explains when
the dense table contributes a separate term and why the model representation
matters.

## 7. A short theorem route

All names below are in the `ATLWeakGames` namespace.

| Step | Declaration |
| --- | --- |
| Formula to ACG meaning | [`MaskProgram.prepareTimed_accepts_iff`](../Lean/ATLWeakGames/MaskProgram.lean#L78) |
| Origin game to shared acceptance game | [`OriginGame.origin_shared_win_iff`](../Lean/ATLWeakGames/OriginGame.lean#L436) |
| Büchi to weak objective | [`OriginWeakGame.origin_objective_iff_weak`](../Lean/ATLWeakGames/OriginWeakGame.lean#L54) |
| Indexed initial vertex to acceptance | [`ConstructedWeakGame.initial_win_iff_accepts`](../Lean/ATLWeakGames/ConstructedWeakGame.lean#L138) |
| Stored edges to the reference construction | [`ConcreteEdges.prepareTimed_correspondence`](../Lean/ATLWeakGames/ConcreteEdges.lean#L235) |
| Concrete solver to its reference result and counter | [`ConcreteDecision.runTimed_refines`](../Lean/ATLWeakGames/ConcreteDecision.lean#L113) |
| Complete input to correct answer and cost | [`ConcreteInputDecision.correct_cost`](../Lean/ATLWeakGames/ConcreteInputDecision.lean#L145) |
| Uniform bound for fixed parameters | [`ConcreteInputDecision.runTimed_uniform`](../Lean/ATLWeakGames/ConcreteInputDecision.lean#L132) |
| Explicit coefficients at unit prices | [`ConcreteInputDecision.unit_correct_cost`](../Lean/ATLWeakGames/ConcreteInputDecision.lean#L155) |

The [claim map](MAIN_RESULT_CLAIMS.json) lists further supporting declarations.
The [verification guide](VERIFY.md) explains how to reproduce the checks.
