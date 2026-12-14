# Source provenance

Author: David Arruga.

The original distribution (v1.0.0) used the Lean sources from revision
`0981b08261de9396b6801b88b7c43232272e2fba`. The current edition revises the
English module documentation and comments. The definitions, statements, proofs
and executable code are unchanged from v1.0.0.
The source revision identifies provenance; it is not fetched or required to build
this package. The package can be verified without its original Git history.

`provenance/source-manifest.json` records SHA-256 hashes for the supplied Lean
files and build configurations. The package checker verifies their integrity,
but hashes are not a substitute for checking the proofs with Lean.

The bundled compiler includes the 74 Lean files of the compiler distribution
with source tree `6adac49217b817516cc649283f002f32278b4fe8` and the same
build configuration. The source manifest records the individual file hashes.
The compiler is a local Lake dependency; building the model checker requires
neither an external compiler checkout nor access to its history.
