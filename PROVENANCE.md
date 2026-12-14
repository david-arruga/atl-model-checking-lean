# Source provenance

Author: David Arruga.

The original distribution (v1.0.0) used the Lean sources from revision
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
with source tree `ab5bddfd8f86022defb7901a47906442b25b4ba4` and the same
build configuration. The source manifest records the individual file hashes.
The compiler is a local Lake dependency; building the model checker requires
neither an external compiler checkout nor access to its history.
