# Reproducing the verification

[Home](../README.md) · [Results](MAIN_RESULT.md) · [Reading guide](READING_GUIDE.md)

## Requirements

Install Git, [elan](https://lean-lang.org/install/) and Python 3.11 or later.
Run all commands from the extracted package root, beside `lakefile.toml`.
`lean-toolchain` selects Lean 4.33.1. `lake-manifest.json` fixes the public
dependencies. Preserve these files when reproducing this version.

The compiler is bundled with the package. Lake downloads the public
dependencies. No separate project checkout is required.

## Inspect the package

```bash
python3 -B scripts/check_package.py
python3 -B -m unittest discover -s scripts -p 'test_*.py' -v
```

The first command validates source hashes, import/target coverage, local guide
links and dependency declarations. The tests exercise verification helpers.
Neither command proves a mathematical theorem.

## Build and inspect the proofs

```bash
lake exe cache get
python3 -B scripts/verify.py
```

The build checks the mathematical sources and their imports.
[Results.lean](../Lean/Verification/Results.lean) lists the signatures and axiom
queries in 26 sections. Each of the 1,356 [selected reports](EXPECTED_AXIOMS.json) must occur
exactly once and use only `propext`, `Classical.choice` and `Quot.sound`.
Missing reports, `sorryAx`, project-specific axioms and native-evaluation axioms
are rejected. Source hashes and actual public dependency revisions are checked.
The script writes logs and a structured report and returns a nonzero exit code
on failure.

CI runs these commands on a source archive without the Git history or local
build products. It may reuse cached public dependencies.

## Interpretation

Successful checking establishes the selected formal statements under their
definitions and hypotheses. The inspected dependencies are transitive, but this
is not an individual report for every declaration in the entire dependency tree.
The [result contract](MAIN_RESULT.md) distinguishes semantic correctness, representation
assumptions and source-operation counts from physical runtime and other claims.
