# ATL Model Checking via Weak Games: A Lean Formalization

**David Arruga**

Given a strategic requirement and a system of interacting agents, does the
system satisfy the requirement? This project formalizes a complete route from
an alternating-time temporal logic (ATL) formula to a model-checking answer:
compile the formula into an automaton over concurrent game structures (ACG),
construct an acceptance game on the supplied finite system, and solve it by
exploiting its proved weak structure.

The semantic foundation is a compiler that preserves **exactly** the meaning
of the formula:

$$
\mathcal C\in\mathcal L(\mathcal A_\varphi)
\quad\Longleftrightarrow\quad
\mathcal C,s_0\models\varphi.
$$

**Soundness** says that an accepted system satisfies the requirement.
**Completeness** says that every system satisfying it is accepted. The automaton
depends on the formula, independently of the system later checked.

The development reuses the ATL-to-ACG compiler, its correctness theorems and
supporting definitions from
[atl-to-acg-lean](https://github.com/david-arruga/atl-to-acg-lean).
The [compiler library is bundled](vendor/ATL_LEAN/README.md) at a fixed source
version, so building this development does not require that repository.
The construction and solver developed here give the complete procedure a
verified source-operation bound of **O(L + NT)** for a fixed number of agents
and fixed primitive prices, under the explicit input representation below.

[**Reading guide**](docs/READING_GUIDE.md) ·
[**Exact results and assumptions**](docs/MAIN_RESULT.md) ·
[**Verification instructions**](docs/VERIFY.md) ·
[**Documentation index**](docs/README.md) ·
[**Migrating to 2.0.0**](PROVENANCE.md#version-200)

## The model-checking problem

A **concurrent game structure (CGS)** describes a system by its states, initial
state, proposition labels, available actions and transition function. At each
step the agents choose actions simultaneously; their joint choice determines
the next state. Labels record facts such as whether the system is safe or a
task has finished.

**ATL** describes what a coalition of agents can guarantee, regardless of the
compatible choices of the other agents. For example,

$$
\langle\langle A\rangle\rangle(\mathrm{safe}\ U\ \mathrm{done})
$$

requires one strategy for coalition A that reaches `done` on every compatible
outcome, with `safe` true at every earlier state. A strategy chooses actions
from the history of system states. A single favourable path is not enough.

**Model checking** asks whether a given formula holds at the initial state of a
given system: does C, s₀ satisfy φ? For finite systems, the procedure returns a
Boolean answer, with the proved guarantee

$$
\operatorname{decide}(\varphi,\mathcal C)=\mathrm{true}
\quad\Longleftrightarrow\quad
\mathcal C,s_0\models\varphi.
$$

Here `decide` denotes the Boolean component of the formal decision entry. The
actual entry returns both the answer and an operation counter.

## From a formula to the verdict

The ACG represents the formula as a finite collection of **obligations**. Its
transitions specify what must hold now and what must be checked after the
agents move. A Büchi condition distinguishes legitimate infinite persistence
from endlessly postponing an obligation that must eventually be fulfilled.

1. **Compile the formula.** Normalize its syntax and allocate the obligations
   and symbolic transition descriptions of Aφ. This stage is independent of C.
2. **Construct the acceptance game on C.** A configuration checks one automaton
   obligation at one system state. Intermediate vertices expose Boolean
   challenges and strategic choices between the players Accept and Reject.
   Directories and consecutive identifiers make those positions available to
   the stored graph and its predecessor arrays.
3. **Use the game's weak structure.** Priorities are bounded and nondecreasing
   along edges, so they eventually stabilize on every infinite play. A proved
   equivalence identifies Büchi acceptance with an eventual even priority.
   The solver processes priorities in descending order, sharing its queue and
   counters across phases to control the total work.
4. **Read the initial answer.** Return the initial vertex's winning label and
   the composed counter, including formula, model and label preparation,
   game construction and solving.

The central challenges are to preserve the acceptance meaning through these
representations, prove the winning labels correct for both players, and bound
the work of the entire execution. A small graph alone would not prove efficient
construction, and a linear solver bound here relies on the proved weak
structure. It is not a bound for arbitrary Büchi games.

The [reading guide](docs/READING_GUIDE.md) follows these connections and points
to the supporting definitions and proofs.

## Main results and scope

| Result | Scope | Entry point |
| --- | --- | --- |
| ATL-to-ACG compilation preserves and reflects satisfaction | The inherited CGS semantics allows infinite state spaces, with finite agents and finite nonempty local move sets | [Compilation with concrete coalition masks](Lean/ATLWeakGames/MaskProgram.lean) |
| Finite model checking returns the correct answer | Typed formulas, explicit joint-transition rows and dense Boolean labels, with their representation certificates | [`ConcreteInputDecision.correct_cost`](Lean/ATLWeakGames/ConcreteInputDecision.lean) |
| The complete source counter is bounded by O(L + NT) | Fixed agent count and declared primitive prices; N is formula node count, T transition-cell count and L dense label-cell count | [`ConcreteInputDecision.runTimed_uniform`](Lean/ATLWeakGames/ConcreteInputDecision.lean) |

The decision entry is `ATLWeakGames.ConcreteInputDecision.runTimed`. It compiles the
formula, prepares the model and labels, constructs the game and solver data,
solves the game, and queries its initial vertex. No precomputed graph, winning
region or strategy is supplied. The representation certificates relate the
input tables to the mathematical CGS; they do not supply the answer.

The semantic compilation bridge uses perfect-information state-history
strategies, finite agents, finite nonempty local action sets and a total
deterministic transition. It can apply to an infinite CGS state space. The
concrete decision entry uses finite indexed propositions and states; finiteness
of the system is required for its terminating computation and complexity
guarantee.

## Complexity at a glance

The table concerns the supplied symbolic representation, explicit joint-action
transition rows, dense Boolean labels and instrumented **source-operation
counters**. The simplified O-bounds fix the number of agents and the declared
primitive prices. Numerical solver coefficients use the established unit-price
convention.

| Stage or quantity | Bound | What is counted |
| --- | --- | --- |
| Formula compilation used by the decision entry | At most 4N + 1; O(N) | Normalization and construction of the retained symbolic `Program`. |
| Signed program states | At most 4N | Automaton-obligation identifiers; this is a size bound. |
| Generated game and priority schedule | V ≤ 92NT + 2; M ≤ 440NT + 4; B ≤ 2N + 6 | Vertices, stored edge occurrences and priority buckets; V and M are O(NT). |
| Weak-game solver and initial answer after preparation | At most 31 + 53V + 27M + 25B; O(V + M + B) | The checked reference bound, transferred to the concrete solver by exact value/counter refinement. |
| Complete decision entry | O(L + NT) | Formula, model and label preparation, game and solver-data construction, solving and the initial answer. |

**Parameters:** N counts nodes in the coded input formula; T counts all complete
joint-action profiles over model states, including profiles with the same
successor; L counts dense Boolean label cells (states × indexed propositions).
V and M count game vertices and stored edge occurrences; B counts generated
priority buckets; a denotes the number of agents.

The complete statement is a uniform inequality

$$
\operatorname{cost}\le K(a,c)\bigl(1+L+NT\bigr),
$$

where c denotes the declared primitive prices and K is independent of formula
and model sizes. The [result inventory](docs/MAIN_RESULT.md#size-and-cost-evidence)
links the stages to their formal evidence. The
[explicit inequalities](docs/MAIN_RESULT.md#parameters-and-explicit-bound)
retain the dependence on a, including 2ᵃ in model preparation. The guarantee
uses the explicit input size T; it does not transfer directly to a compact
transition representation.

Reproducing the verification checks these same formal inequalities. It does not
measure an asymptotic class from examples or guarantee identical elapsed time
on different computers. The results do not certify a parser, backend running
time, peak memory or independent implementations. Winning strategies occur as
proof witnesses; the decision entry does not return them.

## Reproduce the verification

The source package includes the compiler library it uses. With Git, Lean's
toolchain manager and Python 3.11 or later installed, run from its root:

```bash
lake exe cache get
python3 -B scripts/verify.py
```

Run the commands from the extracted archive. Lean 4.33.1 and public dependencies are fixed
by the supplied toolchain and manifests. The compiler source is checked against
the package's SHA-256 inventory before and after verification.

The helper builds `ATLWeakGames` and checks all **1,356 selected axiom reports** against
`propext`, `Classical.choice` and `Quot.sound`.
[VERIFY.md](docs/VERIFY.md) explains the expected output and its scope.

## Find your way through the sources

| Question | Start here |
| --- | --- |
| How does the mathematical argument reach the final Boolean? | [Reading guide](docs/READING_GUIDE.md) |
| What exactly is quantified and counted? | [Main result](docs/MAIN_RESULT.md) and [input contract](docs/MAIN_RESULT.md#quantified-input-contract) |
| Which declarations support each main claim? | [Claim map](docs/MAIN_RESULT_CLAIMS.json) |
| How is the development organized? | [Architecture](docs/ARCHITECTURE.md) |
| What does every module do? | [Complete module map](docs/MODULE_MAP.md) |
| How do I reproduce the checks? | [Verification guide](docs/VERIFY.md) |

`Lean/ATLWeakGames/` contains 120 proof modules. The aggregate and inspection entries
bring the total under `Lean/` to 122 Lean files. The 75 Lean files of the compiler
library are included separately in `vendor/ATL_LEAN/Lean/`.
[Architecture](docs/ARCHITECTURE.md) explains this dependency boundary.

The [dependency checker](scripts/CheckDependencies.lean) independently follows
references in the compiled declarations. The [verification guide](docs/VERIFY.md)
explains how to interpret differences from Lean's printed reports.

## Citation and contributions

Use [CITATION.cff](CITATION.cff) for the software attribution and include the
exact Git commit used in your work. This citation identifies the Lean development.
See [CONTRIBUTING.md](CONTRIBUTING.md) for review and verification instructions.

## License

The Lean sources, verification scripts and build/CI configuration are licensed
under the [Apache License 2.0](LICENSE). Copyright 2026 David Arruga.
See [NOTICE](NOTICE) for the licensing scope. Third-party dependencies retain
their own licenses. Accompanying thesis manuscripts are outside this grant.
