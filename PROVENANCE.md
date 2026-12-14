# Source provenance

Author: David Arruga.

## Reproducing a revision

The tag `v1.0.0` identifies the first distribution. Its module documentation
and verification files predate this edition. Use the instructions
shipped with the revision you check. For a Git checkout, record the output
of `git rev-parse HEAD` when citing or reporting a result.

## Source history

The initial import used Lean sources from development revision
`0981b08261de9396b6801b88b7c43232272e2fba`. The current edition revises module
documentation and groups the signature and axiom queries in
`Lean/Verification/Results.lean`. Proofs use narrower scopes for typeclass
instances and shorter simplifications. The model-checking algorithm and
its correctness and cost results are unchanged. The build does not fetch
the original revision.

`provenance/source-manifest.json` records SHA-256 hashes for the supplied Lean
files and build configurations. The package checker verifies their integrity,
but hashes are not a substitute for checking the proofs with Lean.

The bundled compiler includes the 75 Lean files of the compiler distribution
at [commit `d4cec6f`](https://github.com/david-arruga/atl-to-acg-lean/tree/d4cec6fb9cf0ec924fa125a518c27192d4a35412) and the same
build configuration. The source manifest records the individual file hashes.
The compiler is a local Lake dependency; building the model checker requires
neither an external compiler checkout nor access to its history.
