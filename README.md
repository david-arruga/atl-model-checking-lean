# ATL Model Checking via Weak Games: A Lean Formalization

**David Arruga**

This Lean development compiles alternating-time temporal logic (ATL) formulas
into automata over concurrent game structures (ACGs), constructs a finite weak
game for a supplied finite system, and solves it to decide ATL satisfaction.
The proofs connect the returned Boolean to the original formula and bound the
source-operation counter of the same execution.

The development reuses the ATL-to-ACG compiler, its correctness theorems and
supporting definitions from
[atl-to-acg-lean](https://github.com/david-arruga/atl-to-acg-lean).
The [compiler library is bundled](vendor/ATL_LEAN/README.md) at a fixed source
version, so building this development does not require that repository.
Building on that foundation, it constructs an indexed acceptance game and
solves it using its proved weak structure. The complete procedure has a verified
source-operation bound of **O(L + NT)** for a fixed number of agents and fixed
primitive prices, under the explicit input representation specified below.

[**Reading guide**](docs/READING_GUIDE.md) ·
[**Exact results and assumptions**](docs/MAIN_RESULT.md) ·
[**Verification instructions**](docs/VERIFY.md) ·
[**Documentation index**](docs/README.md)

**Accompanying manuscript:** In preparation. The reading and verification guides
linked above are available with the Lean sources in this repository.

## Results

| Result | Scope | Entry point |
| --- | --- | --- |
| ATL-to-ACG compilation preserves and reflects satisfaction | The inherited CGS semantics allows infinite state spaces, with finite agents and finite nonempty local move sets | [Compilation with concrete coalition masks](Lean/Path2/MaskProgram.lean) |
| Finite model checking returns the correct answer | Typed formulas, explicit joint-transition rows and dense Boolean labels, with their representation certificates | [`ConcreteInputDecision.correct_cost`](Lean/Path2/ConcreteInputDecision.lean) |
| The complete source counter is bounded by O(L + NT) | Fixed agent count and declared primitive prices; N is formula node count, T transition-cell count and L dense label-cell count | [`ConcreteInputDecision.runTimed_uniform`](Lean/Path2/ConcreteInputDecision.lean) |

The decision entry is `Path2.ConcreteInputDecision.runTimed`. It compiles the
formula, prepares the model and labels, constructs the game and solver data,
solves the game, and queries its initial vertex. No precomputed graph, winning
region or strategy is supplied. The representation certificates relate the
input tables to the mathematical CGS; they do not supply the answer.

The construction exploits a proved weak-game structure. Priorities are bounded
and nondecreasing along edges, and acceptance corresponds to eventual even
priority. The solver processes a descending priority schedule with a shared
queue and counters. The [reading guide](docs/READING_GUIDE.md) explains how these
steps connect to ACG Büchi acceptance and where each connection is proved.

These are source-counter bounds under an explicit cost model. Agent dependence,
including coalition-cache preparation with a factor 2^a, remains visible in the
[full inequalities](docs/MAIN_RESULT.md#parameters-and-explicit-bound). The
results do not certify a parser, backend running time, peak memory or
independent implementations. Winning strategies occur as proof witnesses;
the decision entry does not return them.

## Verify this development

The source package includes the compiler library it uses. With Git, Lean's
toolchain manager and Python 3.11 or later installed, run from its root:

```bash
lake exe cache get
python3 -B scripts/verify.py
```

These commands work in an extracted source archive without the original Git
history or private credentials. Lean 4.33.1 and public dependencies are fixed
by the supplied toolchain and manifests. The compiler source is checked against
the package's SHA-256 inventory before and after verification.

The helper builds `Path2` and checks all **1,356 selected axiom reports** against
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

`Lean/Path2/` contains 120 proof modules. The aggregate and inspection entries
bring the project total to 122 Lean files. The 74 unchanged files of the compiler
library are included separately in `vendor/ATL_LEAN/Lean/`.
[Architecture](docs/ARCHITECTURE.md) explains this dependency boundary.

## Citation and contributions

Use [CITATION.cff](CITATION.cff) for the software attribution and include the
exact Git commit used in your work. This citation identifies the Lean development.
See [CONTRIBUTING.md](CONTRIBUTING.md) for review and verification instructions.

## License

The Lean sources, verification scripts and build/CI configuration are licensed
under the [Apache License 2.0](LICENSE). Copyright 2026 David Arruga.
See [NOTICE](NOTICE) for the licensing scope. Third-party dependencies retain
their own licenses. Accompanying thesis manuscripts are outside this grant.
