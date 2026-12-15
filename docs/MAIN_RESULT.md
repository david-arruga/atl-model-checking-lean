# Finite model checking in Lean

[Home](../README.md) · [Reading guide](READING_GUIDE.md) · [Proof chain](#proof-chain-and-traceability) · [Verification](VERIFY.md)

## Main statement

The [decision procedure](../Lean/ATLWeakGames/ConcreteInputDecision.lean#L51-L56)
returns a pair of type `Bool × Nat`. This theorem from
[`ConcreteInputDecision`](../Lean/ATLWeakGames/ConcreteInputDecision.lean#L145-L151)
uses the [section variables](../Lean/ATLWeakGames/ConcreteInputDecision.lean#L15-L18)
listed below. The first conjunct gives the meaning of the Boolean. The second
bounds the operation counter returned alongside it.

```lean
theorem correct_cost (f : Input (Fin k) (Mask a))
    (hlabels : ∀ s x, cells.read s x = true ↔ C.labeling s x) :
    let result := runTimed C c raw h cells f
    (result.1 = true ↔ models C C.s0 (inputMeaning (fun mask => decodeCoal (maskCode mask)) f)) ∧
      result.2 ≤ constant c a + labelCoefficient c * cells.cells.length +
        coefficient c a * inputNodeCount f * TransitionDirectory.mass raw.rows :=
  ⟨runTimed_true_iff_models C c raw h cells f hlabels, runTimed_input_linear C c raw h cells f⟩
```

For a fixed agent count and fixed operation prices, the counter is **O(L + NT)**.
The [explicit inequality](#parameters-and-explicit-bound) accounts for formula,
model and label preparation, game construction, solving and the final lookup.

## Quantified input contract

| Parameter or premise | Meaning | Where it is expressed |
| --- | --- | --- |
| `C : CGS (Fin k) (Fin a) (Fin n)` | Finite indexed propositions, agents and states, an initial state, positive finite local action counts and a total deterministic transition function | [`CGS`](../vendor/ATL_LEAN/Lean/CGS.lean#L21-L26) |
| `f : Input (Fin k) (Mask a)` | Typed ATL syntax with one mask coordinate per agent | [`Input`](../vendor/ATL_LEAN/Lean/ATLExecutable.lean#L1313-L1321) and [`Mask`](../Lean/ATLWeakGames/CoalitionProfile.lean#L13-L14) |
| `raw : TransitionDirectory.Raw (Fin n) a n` | State-ordered rows of local action counts and joint-profile successors, with valid lengths | [`Raw`](../Lean/ATLWeakGames/TransitionDirectory.lean#L103-L105) and [`Row`](../Lean/ATLWeakGames/TransitionDirectory.lean#L13-L16) |
| `h : TransitionDirectoryCGS.Represents C raw` | Row shapes and every encoded transition agree with C | [`Represents`](../Lean/ATLWeakGames/TransitionDirectoryCGS.lean#L15-L20) |
| `cells : DenseInputTable.Raw Bool n k` | Row-major Boolean cell list of length n times k | [`Raw.length_ok`](../Lean/ATLWeakGames/DenseInputTable.lean#L13-L15) |
| `hlabels` | Each Boolean cell is true exactly when C labels that state with that proposition | [Premise of `correct_cost`](../Lean/ATLWeakGames/ConcreteInputDecision.lean#L145-L146) |
| `c : ConcreteInputPrices.Prices` | Primitive prices with unit prices for model preparation | [`Prices`](../Lean/ATLWeakGames/ConcreteInputPrices.lean#L12-L29) |

The CGS and its initial state remain in the Lean API. The transition certificate
`h` is an argument to `runTimed`. The label agreement hypothesis `hlabels` is
required by the correctness theorem.
These premises specify how the data represent the system. Neither assumes
satisfaction of the formula. Proof construction
and validation of arbitrary external input files are not charged runtime stages.
The API consumes typed data.

The syntax includes truth, falsity, propositions, unrestricted negation,
disjunction, and the strategic next, globally and until constructors. The decision theorem
covers this ATL syntax.

## Two distinct semantic results

### Formula compilation

For `f : Input P (Mask a)`, let p be the Program returned by
[`InputCompiler.compileTimed f`](../Lean/ATLWeakGames/InputCompiler.lean#L17). Its value equals `compileInput f`. With concrete
mask decoding and complement, the ACG denoted by p accepts from state s exactly
when the original input meaning holds at s. This semantic claim has no finite
state-space premise. [`MaskProgram.prepareTimed_accepts_iff`](../Lean/ATLWeakGames/MaskProgram.lean#L78) states it for the
same compiled Program inside the separately prepared indexed bundle.

The compiler counter is at most **1 + 4N**. The signed Program has at most **4N**
states (`2 * p.store.next <= 4N`). These are separate cost and size claims.
`programACG` is a semantic interpretation of the executable Program; these
results do not claim that a textual or fully expanded automaton transition
table is separately materialized in linear time.

### Finite decision and total source counter

Under the input contract above, let `result` denote the pair returned by

`ATLWeakGames.ConcreteInputDecision.runTimed C c raw h cells f`.

- [`ConcreteInputDecision.runTimed_true_iff_models`](../Lean/ATLWeakGames/ConcreteInputDecision.lean#L72) characterizes `true`.
- [`ConcreteInputDecision.runTimed_false_iff_not_models`](../Lean/ATLWeakGames/ConcreteInputDecision.lean#L81) characterizes `false`.
- [`ConcreteInputDecision.runTimed_cost`](../Lean/ATLWeakGames/ConcreteInputDecision.lean#L64) splits `result.2` into stage counters and fixed overhead.

The entry constructs its own program, tables, graph, priority cap, predecessor
arrays and winning labels. The [other input interfaces](ARCHITECTURE.md#choosing-an-entry-point)
expose different assumptions about supplied data.

## Parameters and explicit bound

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
and the [unit-price identities](../Lean/ATLWeakGames/ConcreteInputPrices.lean#L75-L102).
The result keeps model preparation separate from the work proportional to NT.

```math
\begin{aligned}
\mathrm{cost} \le{}&851+64a+14a^2+5L+4N\\
 &+\bigl(43+21a+(51+32a)2^a\bigr)T\\
 &+\bigl(64492+13952a+1540a^2\bigr)NT.
\end{aligned}
```

The factor $2^a$ multiplies T in model preparation. The first inequality absorbs
this term into the coefficient of NT using N ≥ 1. For general primitive prices,
[`runTimed_uniform`](../Lean/ATLWeakGames/ConcreteInputDecision.lean#L132)
proves `cost <= K(a,c)*(1+L+N*T)`, where K depends
only on agents and prices. N and T are positive for these inputs, so this is the
claimed O(L+NT) source bound. The uniform inequality is the formal statement in Lean.

### When the label term matters

For $n$ states and $k$ indexed propositions, $L=nk$. Every state admits at
least one joint profile, so [the state count is bounded by the transition count](../Lean/ATLWeakGames/TransitionDirectoryCGS.lean#L44).
If $k$ is fixed or grows at most linearly with $N$, then $L=O(NT)$ and
the complete bound simplifies to $O(NT)$.

For an atomic formula, one joint profile per state and $k=n$, we instead
have $N=1$, $T=n$ and $L=n^2$. At unit prices,
[preparing the label table](../Lean/ATLWeakGames/DenseInputTable.lean#L71-L74)
alone costs $3+5n^2$. The full input contract allows this family.

### Size and cost evidence

The [README](../README.md#complexity-at-a-glance) summarizes the following
bounds. Size counts objects. The operation counter measures the work of
constructing and using them.

| Quantity | Bound | Evidence |
| --- | --- | --- |
| Symbolic compilation | 1 + 4N operations | [`InputCompiler.compileTimed_linear`](../Lean/ATLWeakGames/InputCompiler.lean#L41) |
| Signed program states | 4N | [`MaskProgram.prepareTimed_states`](../Lean/ATLWeakGames/MaskProgram.lean#L56) |
| Vertices | V ≤ 92NT + 2 | [`ConcreteCapped.compiled_vertexCount_bound`](../Lean/ATLWeakGames/ConcreteCapped.lean#L97) |
| Stored edge occurrences | M ≤ 440NT + 4 | [`ConcreteEdges.compiled_prepareTimed_length`](../Lean/ATLWeakGames/ConcreteEdges.lean#L291) |
| Priority buckets | B ≤ 2N + 6 | [`ConcreteCapped.compiled_cap_bound`](../Lean/ATLWeakGames/ConcreteCapped.lean#L91) and [`bucketCount`](../Lean/ATLWeakGames/ConcreteDecision.lean#L18) |
| Solver and initial lookup at unit prices | 31 + 53V + 27M + 25B operations | [`OriginDecision.runTimed_unit_cost`](../Lean/ATLWeakGames/OriginDecision.lean#L75) and [`ConcreteDecision.runTimed_refines`](../Lean/ATLWeakGames/ConcreteDecision.lean#L113) |
| Complete counter | K(a,c)(1 + L + NT) | [`ConcreteInputDecision.runTimed_uniform`](../Lean/ATLWeakGames/ConcreteInputDecision.lean#L132) |

The solver starts from prepared data. The [composed solver bound](../Lean/ATLWeakGames/ConcreteDecision.lean#L186)
uses the equality of predecessor mass and stored edge count. Phases share
their queue and counters, so summing work over priorities incurs no extra
factor of B on graph traversal. The numerical coefficients are upper bounds.
They carry no claim of optimality.

## Proof chain and traceability

The [claim map](MAIN_RESULT_CLAIMS.json) groups the formal evidence by subject.
All declarations below have the prefix `ATLWeakGames.`.

| Link | Lean evidence |
| --- | --- |
| Formula and concrete masks | [`MaskProgram.compiled_erasure`](../Lean/ATLWeakGames/MaskProgram.lean#L22), [`MaskInput.mapped_meaning`](../Lean/ATLWeakGames/MaskInput.lean#L64), [`MaskProgram.prepareTimed_accepts_iff`](../Lean/ATLWeakGames/MaskProgram.lean#L78) |
| Shared and origin games | [`OriginGame.origin_shared_win_iff`](../Lean/ATLWeakGames/OriginGame.lean#L436) |
| Büchi and weak objectives | [`OriginWeakGame.origin_objective_iff_weak`](../Lean/ATLWeakGames/OriginWeakGame.lean#L54) |
| Indexed game and ACG acceptance | [`ConstructedWeakGame.initial_win_iff_accepts`](../Lean/ATLWeakGames/ConstructedWeakGame.lean#L138) |
| Stored edges, totality and multiplicities | [`ConcreteEdges.prepareTimed_correspondence`](../Lean/ATLWeakGames/ConcreteEdges.lean#L235), [`ConcreteAdjacency.prepareTimed_total`](../Lean/ATLWeakGames/ConcreteAdjacency.lean#L107), [`ConcreteSolverData.prepared_pred_mass`](../Lean/ATLWeakGames/ConcreteSolverData.lean#L76) |
| Both winning regions | [`ConcreteDecision.labelledTimed_all_assigned`](../Lean/ATLWeakGames/ConcreteDecision.lean#L63), [`ConcreteDecision.label_true_iff_wins`](../Lean/ATLWeakGames/ConcreteDecision.lean#L71), [`ConcreteDecision.label_false_iff_wins`](../Lean/ATLWeakGames/ConcreteDecision.lean#L81) |
| Equality of solver results and counters | [`ConcreteDecision.runTimed_refines`](../Lean/ATLWeakGames/ConcreteDecision.lean#L113) |
| Correct answer and total cost | [`ConcreteInputDecision.correct_cost`](../Lean/ATLWeakGames/ConcreteInputDecision.lean#L145), [`ConcreteInputDecision.unit_correct_cost`](../Lean/ATLWeakGames/ConcreteInputDecision.lean#L155) |

The linear solver relies on the proved weak structure of this acceptance game.
The bound does not extend to arbitrary Büchi or parity games.

## Cost-model boundary

The instrumented counter assigns prices to primitive operations such as
array access and arithmetic. Model preparation uses its own unit convention.
The bound applies to explicit joint transitions. With two actions per agent,
one state already has $2^a$ joint profiles. A compact encoding can describe
the same transitions in much less space.

Comparisons with other complexity bounds require corresponding measures of
formula size, transitions and labeling, and compatible assumptions about
the number of agents. The theorem concerns the declared source operations.
CPU time, bit complexity and peak memory require separate analyses.

## Verification scope

The compilation, finite decision and complete preparation/construction/solving
counter have the separate verified contracts stated above. Winning strategies
occur as proof witnesses; the decision entry returns a Boolean and a counter,
not a strategy. External parsing, identifier conversion, untrusted-input
validation and backend-cost refinements are outside this typed-input result.
Independently implemented programs and empirical benchmarks require their own
evidence.

The [verification guide](VERIFY.md) explains how to check the source package.
