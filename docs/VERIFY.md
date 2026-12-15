# Reproducing the verification

[Home](../README.md) · [Results](MAIN_RESULT.md) · [Reading guide](READING_GUIDE.md)

## Requirements

Install Git, [elan](https://lean-lang.org/install/) and Python 3.11 or later.
Run all commands from the repository or extracted archive root, beside `lakefile.toml`.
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

On success the final line is `LEAN_CHECKED_SELECTED_LAYER`. The script saves
`RESULT.json` and the logs under `evidence/runs/<UTC timestamp>/` by default.
To choose a directory, pass `--out DIRECTORY` to the verification script.
The status `STATIC_ONLY_NOT_LEAN_CHECKED` covers source checks only.

To inspect the main results after building, find
[the final queries](../Lean/Verification/Results.lean#L4121-L4128) in the
inspection entry and search `axioms.log` for `ConcreteInputDecision.correct_cost`.
The corresponding [statement and proof](../Lean/ATLWeakGames/ConcreteInputDecision.lean#L145-L151)
use the [input contract](MAIN_RESULT.md#quantified-input-contract).

[Results.lean](../Lean/Verification/Results.lean) lists the signatures and axiom
queries in 26 sections. Each of the 1,356 [selected reports](EXPECTED_AXIOMS.json) must occur
exactly once and use only `propext`, `Classical.choice` and `Quot.sound`.
Missing reports, `sorryAx`, project-specific axioms and native-evaluation axioms
are rejected. Source hashes and actual public dependency revisions are checked.
The script writes logs and a structured report and returns a nonzero exit code
on failure.

CI runs these commands on a source archive without the Git history or local
build products. It may reuse cached public dependencies.

## Checking transitive dependencies

Lean 4.33.1 can omit dependencies in the cached reports of imported
inductive types when a type and its constructors refer to one another
([Lean issue #15226](https://github.com/leanprover/lean4/issues/15226)).
A shorter printed list need not imply a weaker logical dependency.

The verifier also runs [CheckDependencies.lean](../scripts/CheckDependencies.lean).
It imports the compiled modules without loading the axiom-report extension,
reads references in types, bodies and constructors, and traces each reachable
axiom back to the selected declarations. Cycles are visited without assigning
a partial list to a declaration. Both checks use the same allowlist.

The inspection entry pairs each `#check` with its corresponding `#print axioms`.
The verifier also checks every reference in the [claim map](MAIN_RESULT_CLAIMS.json)
against the declaring module and transitive axiom set obtained from Lean. This
checks the citations. Reviewing the mathematical interpretation of a statement
still requires reading it.

The evidence directory includes `selected-names.json`, `declaring-modules.json`
and `dependencies.json`.
The structured report preserves the printed results separately from
`graph_axioms`. An incomplete printed list is recorded under
`incomplete_imported_reports`. A missing declaration, a reported dependency
absent from the graph or an unapproved axiom fails verification. This is a
second dependency calculation using Lean's environment, not a second kernel.

## Interpretation

Successful checking establishes the selected formal statements under their
definitions and hypotheses. The inspected dependencies are transitive, but this
is not an individual report for every declaration in the entire dependency tree.
The [result contract](MAIN_RESULT.md) distinguishes semantic correctness, representation
assumptions and source-operation counts from physical runtime and other claims.
