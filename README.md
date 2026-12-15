# ATL model checking via weak games in Lean 4

**David Arruga**

[Main theorem](Lean/ATLWeakGames/ConcreteInputDecision.lean#L145-L151) · [Worked example](docs/READING_GUIDE.md#worked-example) · [Proof guide](docs/READING_GUIDE.md#1-formula-meaning-and-compilation) · [Results and bounds](docs/MAIN_RESULT.md) · [Verification](docs/VERIFY.md)

Can a coalition guarantee that a task finishes while the system stays safe
until completion? **This Lean 4 development decides whether a formula of
alternating-time temporal logic (ATL) holds at the initial state of a finite
concurrent game structure (CGS).** It constructs a weak acceptance game,
computes the winning player at every vertex and reads the initial answer.

In a CGS, agents choose actions simultaneously and their joint choice
determines a unique successor. A coalition must have one strategy that
works against every compatible response. Strategies observe the full
history of states.

## Main result

The [decision procedure](Lean/ATLWeakGames/ConcreteInputDecision.lean#L51-L56)
returns a Boolean $b$ and an operation count $w$. For the decoded formula
$\varphi$ and the represented system $\mathcal C$, Lean proves both guarantees
for the same execution.

```math
\begin{aligned}
b=\mathrm{true} &\quad\Longleftrightarrow\quad \mathcal C,s_0\models\varphi,\\
w &\le K(a,c)\,(1+L+NT).
\end{aligned}
```

The complete counter is **O(L + NT)** for a fixed number of agents $a$ and
fixed operation prices $c$.

| Input size | What counts |
| --- | --- |
| *N* | Nodes in the typed formula, including negations |
| *T* | Joint-action profiles across all states, even when several lead to the same successor |
| *L* | Boolean label cells in the dense table, one per state and indexed proposition |

The [input contract](docs/MAIN_RESULT.md#quantified-input-contract) requires
explicit transition rows and labels that agree with the CGS. The procedure
prepares those tables, compiles the formula, builds the graph and solves it.
The bound covers these steps and the final lookup. It measures operations in
the Lean definitions. Parsing, physical running time and peak memory are outside
its scope.

To inspect the statements after building, use the following in a Lean file.

```lean
import ATLWeakGames

#check ATLWeakGames.ConcreteInputDecision.correct_cost
#check ATLWeakGames.ConcreteInputDecision.runTimed_uniform
```

[Correctness and cost](Lean/ATLWeakGames/ConcreteInputDecision.lean#L145-L151) ·
[Uniform bound](Lean/ATLWeakGames/ConcreteInputDecision.lean#L132-L141) ·
[Bound at unit prices](Lean/ATLWeakGames/ConcreteInputDecision.lean#L155-L163)

## Why a weak game suffices

The [companion project](https://github.com/david-arruga/atl-to-acg-lean)
compiles a formula into an automaton over concurrent game structures (ACG).
Its [bundled library](PROVENANCE.md#bundled-compiler) supplies the ATL semantics,
the compiler and the acceptance theory. The same automaton can be used on
different systems, including [infinite ones](docs/MAIN_RESULT.md#formula-compilation).
The decision procedure here requires a finite system.

The indexed game constructed here records which formula obligation gave
rise to each intermediate position. This lets us assign [bounded, nondecreasing priorities](Lean/ATLWeakGames/OriginWeakGame.lean#L30-L50).
Every infinite play eventually stays at one priority. Lean proves that
[Büchi acceptance is equivalent to an even final priority](Lean/ATLWeakGames/OriginWeakGame.lean#L54-L60)
on legal plays of this game.

The solver processes priorities from highest to lowest, sharing a queue and
counters across phases. It [classifies both winning regions](Lean/ATLWeakGames/ConcreteDecision.lean#L63-L88).
The players are Accept and Reject. The answer is `true` exactly when
Accept wins at the initial vertex. Strategies serve as proof witnesses.

[Follow a two-state example](docs/READING_GUIDE.md#worked-example) from the
coalition's choice to the winning label, including a change that reverses the answer.

## Complexity at a glance

| Stage | Bound |
| --- | --- |
| [Compile the symbolic program](Lean/ATLWeakGames/InputCompiler.lean#L41-L46) | At most 4N + 1 operations and at most [4N signed program states](Lean/ATLWeakGames/MaskProgram.lean#L56-L59) |
| [Game size](docs/MAIN_RESULT.md#size-and-cost-evidence) | V ≤ 92NT + 2 vertices, M ≤ 440NT + 4 stored edge occurrences and B ≤ 2N + 6 priority buckets |
| [Solve the prepared game and read the answer](Lean/ATLWeakGames/OriginDecision.lean#L75-L79) | At most 31 + 53V + 27M + 25B operations at unit prices |

The [full inequality](docs/MAIN_RESULT.md#parameters-and-explicit-bound)
separates the cost of model preparation, including its $2^a$ factor.
[When can we absorb the label term?](docs/MAIN_RESULT.md#when-the-label-term-matters)

## Reproduce the verification

With Git, [elan](https://lean-lang.org/install/) and Python 3.11 or later,
run these commands at the repository root. The package pins Lean 4.33.1 and
includes the compiler sources.

```bash
lake exe cache get
python3 -B scripts/verify.py
```

The [verification workflow](.github/workflows/verify.yml) builds the library,
checks 1,356 selected declarations and compares Lean's printed axiom reports
with a traversal of compiled declarations. The [verification guide](docs/VERIFY.md)
explains the permitted axioms and how to interpret the evidence.

## Explore and cite

- [Proof route](docs/READING_GUIDE.md#7-a-short-theorem-route) · [Architecture](docs/ARCHITECTURE.md) · [All 120 modules](docs/MODULE_MAP.md)
- [Claim map](docs/MAIN_RESULT_CLAIMS.json) · [Documentation](docs/README.md) · [Source history and migration](PROVENANCE.md)
- [Citation metadata](CITATION.cff) · [Contributing](CONTRIBUTING.md) · [Apache 2.0](LICENSE) · [License scope](NOTICE)

Cite the software version and exact Git commit used. Copyright 2026 David Arruga.
