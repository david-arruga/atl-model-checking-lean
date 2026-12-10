# Source provenance

Author: David Arruga.

The mathematical sources in this distribution were copied without modification
from the verified development at source revision `0981b08261de9396b6801b88b7c43232272e2fba`.
The source revision identifies provenance; it is not fetched or required to build
this package. The package can be verified without its original Git history.

`provenance/source-manifest.json` records SHA-256 hashes for the supplied Lean
files and build configurations. The package checker verifies their integrity,
but hashes are not a substitute for checking the proofs with Lean.

The bundled compiler library contains the same 74 Lean files and unchanged build
configuration as the compiler distribution at source revision
`45482bc7fa381fa1ef2ad2ae1986d911c66dbe14`. Its identity is also included in the
source manifest. The model-checking library remains a separate Lake package;
its local dependency replaces a private Git download, not a mathematical theorem.
