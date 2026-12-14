# Finite model checking: main result and proof contract

This document states the input assumptions, semantic guarantees and
source-operation bounds of `ConcreteInputDecision.runTimed`. The
[reading guide](READING_GUIDE.md) explains the construction and proof route;
[VERIFY.md](VERIFY.md) gives the build and inspection commands.

## Main statement

For a finite concurrent game structure represented by explicit joint-transition
rows and a dense Boolean labeling table, and an ATL formula represented by typed
syntax with concrete coalition masks, the procedure returns a Boolean equivalent
to ATL satisfaction at the designated initial state. Its execution compiles the formula,
prepares the model and label tables, constructs an indexed game, and solves that
game. The returned source-operation counter includes all these stages and is
bounded by **O(L + NT)** for fixed agent count and fixed source-operation prices.
Here N is formula node count, T is the number of explicit joint-transition cells,
and L is the number of dense Boolean label cells. Correctness and the explicit
counter inequality for the same returned result are checked in Lean.

This is the finite decision theorem. The separate compiler theorem preserves ATL
meaning on arbitrary state types, including infinite state spaces, with finitely
many agents and finite nonempty local action sets as in the inherited CGS type.
It does not supply a terminating decision procedure for infinite models.

## Quantified input contract

| Parameter or premise | Meaning | Where it is expressed |
| --- | --- | --- |
| `C : CGS (Fin k) (Fin a) (Fin n)` | Finite indexed propositions, agents and states; designated initial state, positive finite local action counts and deterministic total transition function | Imported `CGS`; concrete entry signature |
| `f : Input (Fin k) (Mask a)` | Typed ATL syntax; coalition masks have exactly a coordinates | Pinned `ATLExecutable.Input`; concrete entry signature |
| `raw : TransitionDirectory.Raw (Fin n) a n` | State-ordered rows of local action counts and joint-profile successors, with valid lengths | `TransitionDirectory.Raw` and `Row` |
| `h : TransitionDirectoryCGS.Represents C raw` | Row shapes and every encoded transition agree with C | `shape_eq` and `transition_eq` |
| `cells : DenseInputTable.Raw Bool n k` | Row-major Boolean cell list of length n times k | `cells.length_ok` |
| `hlabels` | Each Boolean cell is true exactly when C labels that state with that proposition | Premise of final correctness theorems |
| `c : ConcreteInputPrices.Prices` | Declared source-operation prices; model preparation keeps its existing unit convention | Counter definitions and bounds |

The mathematical CGS parameter and its initial state remain in the Lean API.
The representation premises certify the meaning of the supplied data; they do
not assume that the formula holds or supply a winning answer. Proof construction
and validation of arbitrary external input files are not charged runtime stages.
The API consumes typed data, rather than bytes or textual formulas.

The syntax includes truth, falsity, propositions, unrestricted negation,
disjunction, and the strategic next, globally and until constructors. This is
the implemented ATL syntax, not an ATL* model-checking claim.

## Two distinct semantic results

### Formula compilation

For `f : Input P (Mask a)`, let p be the Program returned by
`InputCompiler.compileTimed f`. Its value equals `compileInput f`. With concrete
mask decoding and complement, the ACG denoted by p accepts from state s exactly
when the original input meaning holds at s. This semantic claim has no finite
state-space premise. `MaskProgram.prepareTimed_accepts_iff` states it for the
same compiled Program inside the separately prepared indexed bundle.

The compiler counter is at most **1 + 4N**. The signed Program has at most **4N**
states (`2 * p.store.next <= 4N`). These are separate cost and size claims.
`programACG` is a semantic interpretation of the executable Program; these
results do not claim that a textual or fully expanded automaton transition
table is separately materialized in linear time.

### Finite decision and total source counter

Under the input contract above, let `result` denote the pair returned by

```lean
ATLWeakGames.ConcreteInputDecision.runTimed C c raw h cells f
```

Then `result.1 = true` iff C satisfies `inputMeaning` of f at `C.s0`, and
`result.1 = false` iff it does not. The same `result.2` satisfies the explicit
bound below. These are the existing declarations
`ATLWeakGames.ConcreteInputDecision.correct_cost`,
`ATLWeakGames.ConcreteInputDecision.unit_correct_cost` and
`ATLWeakGames.ConcreteInputDecision.runTimed_false_iff_not_models`.

No compiled Program, prepared model, graph, cap, rank table, predecessor graph,
strategy or winner is supplied to this entry. Formula/model/label preparation
is performed inside it. The dense reader and concrete move/transition operations
are installed internally; the supplied-interface entry is a separate
API with its original assumptions.

## Parameters and explicit bound

The bounds use the following size parameters:

| Symbol | Exact quantity |
| --- | --- |
| a | Number of agents |
| n | Number of states |
| k | Number of indexed propositions |
| N | `inputNodeCount f` |
| L | `cells.cells.length = n * k` |
| T | `TransitionDirectory.mass raw.rows = sum_s product_i C.num_moves i s` |
| V | Number of indexed game vertices |
| M | Number of stored edge occurrences, including multiplicities |
| B | Number of generated priority buckets |

Under the unit-price convention,
[`unit_correct_cost`](../Lean/ATLWeakGames/ConcreteInputDecision.lean#L155)
bounds the counter returned with the Boolean answer.

```math
\begin{aligned}
\mathrm{cost} \le{}& 851+64a+14a^2+5L\\
 &+\bigl(64539+13973a+1540a^2+(51+32a)2^a\bigr)NT.
\end{aligned}
```

To see where the agent count enters the bound, start with
[`runTimed_cost_separated`](../Lean/ATLWeakGames/ConcreteInputDecision.lean#L90).
Substitute [`modelCoefficient`](../Lean/ATLWeakGames/ConcreteInputPrices.lean#L29)
and the [unit-price identities](../Lean/ATLWeakGames/ConcreteInputPrices.lean#L75-L101).
The result keeps model preparation separate from the work proportional to NT.

```math
\begin{aligned}
\mathrm{cost} \le{}&851+64a+14a^2+5L+4N\\
 &+\bigl(43+21a+(51+32a)2^a\bigr)T\\
 &+\bigl(64492+13952a+1540a^2\bigr)NT.
\end{aligned}
```

The factor 2^a multiplies T in model preparation. The first inequality absorbs
this term into the coefficient of NT using N ≥ 1. For general primitive prices,
[`runTimed_uniform`](../Lean/ATLWeakGames/ConcreteInputDecision.lean#L132)
proves `cost <= K(a,c)*(1+L+N*T)`, where K depends
only on agents and prices. N and T are positive for these inputs, so this is the
claimed O(L+NT) source bound. The checked statement is a uniform inequality;
no additional `Asymptotics.IsBigO` declaration is being claimed.

The graph bounds are `V <= 92*N*T+2`, `M <= 440*N*T+4` and `B <= 2*N+6`.
The reference unit solver/answer bound is `31+53*V+27*M+25*B`; the concrete
solver has exact value/counter refinement to that solver. Multiple priority
phases share the queue and counters, so their aggregate bound does not multiply
the graph size by the number of priority levels.

These constants are conservative source-counter bounds; they are not
benchmarks or claims of optimal constants.

### Size and cost evidence

The [README summary](../README.md#complexity-at-a-glance) abbreviates these
existing inequalities and representation results. Object sizes and operation
counts are separate claims, even when both simplify to the same O-bound.

| Summary | Existing evidence | Interpretation |
| --- | --- | --- |
| Program compilation costs at most 1 + 4N | `InputCompiler.compileTimed_linear` in [InputCompiler](../Lean/ATLWeakGames/InputCompiler.lean) | Compilation stage of the full decision procedure. |
| At most 4N signed program states | `MaskProgram.prepareTimed_states` in [MaskProgram](../Lean/ATLWeakGames/MaskProgram.lean) | Counts obligation identifiers in the returned compiled Program. |
| V ≤ 92NT + 2 | `ConcreteCapped.compiled_vertexCount_bound` in [ConcreteCapped](../Lean/ATLWeakGames/ConcreteCapped.lean) | Size of the constructed indexed game. |
| M ≤ 440NT + 4 | `ConcreteEdges.compiled_prepareTimed_length` in [ConcreteEdges](../Lean/ATLWeakGames/ConcreteEdges.lean) | Stored edge occurrences, retaining multiplicities. |
| B ≤ 2N + 6 | `ConcreteCapped.compiled_cap_bound`, the `ConcreteDecision.bucketCount` definition and its use in `compiled_runTimed_bound` in [ConcreteDecision](../Lean/ATLWeakGames/ConcreteDecision.lean) | The number of generated buckets is bounded from the computed cap. |
| Unit solver and answer counter ≤ 31 + 53V + 27M + 25B | `OriginDecision.runTimed_unit_cost` in [OriginDecision](../Lean/ATLWeakGames/OriginDecision.lean); `ConcreteDecision.runTimed_refines` in [ConcreteDecision](../Lean/ATLWeakGames/ConcreteDecision.lean) | Exact result/counter refinement transports the reference bound; predecessor mass counts the stored edge occurrences. |
| Complete counter ≤ K(a,c)(1 + L + NT) | `ConcreteInputDecision.runTimed_uniform`, alongside `correct_cost`, in [ConcreteInputDecision](../Lean/ATLWeakGames/ConcreteInputDecision.lean) | Includes preparation, construction and solving for the same returned answer. |

For fixed a and prices c, the last row gives O(L + NT). The solver row alone
starts from prepared game data; the last row is what justifies including all
construction work. Re-running verification checks these formal statements. It
does not infer an asymptotic law from example timings or prescribe the elapsed
time of the Lean build.

## Proof chain and traceability

| Link | Selected Lean evidence | Role |
| --- | --- | --- |
| Original formula to ACG meaning | `ATLWeakGames.MaskProgram.prepareTimed_accepts_iff` | Correct compilation at every state; arbitrary state type |
| Concrete masks to the semantic Program | `ATLWeakGames.MaskProgram.compiled_erasure`; `ATLWeakGames.MaskInput.mapped_meaning` | Representation agreement used in proofs |
| Shared acceptance game to origin game | `ATLWeakGames.OriginGame.origin_shared_win_iff` | Two-way winning-region transport |
| Büchi objective to weak objective | `ATLWeakGames.OriginWeakGame.origin_objective_iff_weak` | Same legal plays; bounded nondecreasing priorities |
| Constructed indexed game to ACG acceptance | `ATLWeakGames.ConstructedWeakGame.initial_win_iff_accepts` | Indexed graph has the required acceptance meaning |
| Indexed graph and stored data | `ATLWeakGames.ConcreteEdges.prepareTimed_correspondence`; `ATLWeakGames.ConcreteSolverData.prepared_pred_mass` | Concrete edges and predecessor multiplicities |
| Native solver to both winning regions | `ATLWeakGames.ConcreteDecision.label_true_iff_wins`; `ATLWeakGames.ConcreteDecision.label_false_iff_wins`; `ATLWeakGames.ConcreteDecision.labelledTimed_all_assigned` | Every vertex receives the correct winner |
| Concrete solver to reference solver | `ATLWeakGames.ConcreteDecision.runTimed_refines` | Exact Boolean and counter agreement |
| Typed input to correct decision and total counter | `ATLWeakGames.ConcreteInputDecision.correct_cost`; `ATLWeakGames.ConcreteInputDecision.unit_correct_cost` | Complete stage composition for the same result |

The linear solver exploits the weak structure of the constructed game. This is
not a claim that arbitrary Büchi or parity games can be solved in linear time.
The ACG Büchi interpretation and the weak-game solving objective are connected
by proved equivalences, which justify using the solver for ACG acceptance.

The machine-readable [claim map](MAIN_RESULT_CLAIMS.json) records the supporting
declarations, source paths and selected axiom dependencies for each claim.

## Cost-model boundary

The Lean theorems bound the instrumented counter returned alongside the result.
They also prove that this result has the intended semantics. Source inspection
and the component equations document how operations are charged. A refinement
to a particular allocator, compiler backend, heap model or bit-operation machine
is a distinct result and is not supplied by the counter theorem alone.

This is a **verified source-operation bound under the stated primitive-price
model**. It does not bound CPU running time, bit complexity or total peak memory.
Arrays, natural-number arithmetic and fixed-size record operations retain the
explicit model used by the component counters.

The asymptotic statement assumes a **fixed number of agents and an explicit
joint-transition representation**. T counts joint-transition cells, not states;
the constant depends on a. The bound does not transfer directly to a compact or
factored transition representation. With two actions per agent, one state already
has 2^a joint profiles. L is a dense label-cell count, rather than a sparse labeling size or
the bit length of an input file. A comparison with O(|formula|*|model|) in another
work must first align these representations and size measures; no optimality or
novelty claim follows from the source-counter theorem alone.

## Verification scope

The compilation, finite decision and complete preparation/construction/solving
counter have the separate verified contracts stated above. Winning strategies
occur as proof witnesses; the decision entry returns a Boolean and a counter,
not a strategy. External parsing, identifier conversion, untrusted-input
validation and backend-cost refinements are outside this typed-input result.
Independently implemented programs and empirical benchmarks require their own
evidence.

The [verification guide](VERIFY.md) explains how to check the source package.
