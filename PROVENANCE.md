# Source provenance

Author: David Arruga.

## Version 2.0.0

The [first distribution](https://github.com/david-arruga/atl-model-checking-lean/releases/tag/v1.0.0)
used the Git tag `v1.0.0` and the Lake package version `0.0.2`. Starting with
2.0.0, the root [Lake package](lakefile.toml) and [citation metadata](CITATION.cff)
use the same version. The major version change marks a source compatibility
break for Lean users.

### Updating imports and calls

| In 1.0.0 | In 2.0.0 |
| --- | --- |
| Lake package `PATH2` | `ATLWeakGames` |
| `lake build Path2` | `lake build ATLWeakGames` |
| `import Path2` | `import ATLWeakGames` |
| `import Path2.ConcreteInputDecision` | `import ATLWeakGames.ConcreteInputDecision` |
| `Path2.ConcreteInputDecision.runTimed` | `ATLWeakGames.ConcreteInputDecision.runTimed` |
| `Lean/Verification/M1.lean` | [`Lean/Verification/Results.lean`](Lean/Verification/Results.lean) |

Replace the `Path2.` prefix on other imports and qualified names as well.
Some helper declarations omit unused instance arguments. Check calls using
`@` against their new signatures. The [module map](docs/MODULE_MAP.md)
lists individual imports.

To inspect the decision theorem and the uniform bound in a Lean file, use

```lean
import ATLWeakGames

#check ATLWeakGames.ConcreteInputDecision.correct_cost
#check ATLWeakGames.ConcreteInputDecision.runTimed_uniform
```

The [result contract](docs/MAIN_RESULT.md) states the representation premises
and the assumptions on primitive costs. The [verification guide](docs/VERIFY.md)
explains how to reproduce the build and both dependency checks.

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
build configuration. Its local Lake version `0.1.0` belongs to that pinned
compiler revision. The enclosing model checker has its own version, 2.0.0.
The source manifest records the individual file hashes.
Lake builds this local dependency directly from the bundled sources.
