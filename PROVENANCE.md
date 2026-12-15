# Source provenance

Author: David Arruga.

## Version 2.0.1

This maintenance release preserves the mathematical statements, proofs,
module names and imports of [2.0.0](https://github.com/david-arruga/atl-model-checking-lean/releases/tag/v2.0.0).
The model-checking algorithm and its operation bounds are unchanged.

- The [main theorem](Lean/ATLWeakGames/ConcreteInputDecision.lean#L145-L151)
  connects the Boolean answer and the source-operation bound for one execution.
  The [reading guide](docs/READING_GUIDE.md#worked-example) illustrates strategic
  until on two states and links each step of the proof to Lean.
- The [verification tools](docs/VERIFY.md#checking-transitive-dependencies)
  now pair each signature check with its axiom query and compare the
  [claim map](docs/MAIN_RESULT_CLAIMS.json) with the declaring modules and
  transitive axiom dependencies in the compiled environment.
- The [bundled compiler](#bundled-compiler) now matches `ATL_LEAN` 2.0.1.
  Lean 4.33.1 and the public dependency revisions remain fixed.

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
`0981b08261de9396b6801b88b7c43232272e2fba`. Version 2.0.0 revised module
documentation and grouped the signature and axiom queries in
`Lean/Verification/Results.lean`. Proofs use narrower scopes for typeclass
instances and shorter simplifications. The model-checking algorithm and
its correctness and cost results are unchanged. The build does not fetch
the original revision.

`provenance/source-manifest.json` records SHA-256 hashes for the supplied Lean
files, build configurations, axiom inventory and claim map. The package checker
verifies their integrity. Lean checks the proofs.

### Bundled compiler

The [2.0.0 model checker](https://github.com/david-arruga/atl-model-checking-lean/releases/tag/v2.0.0)
bundled the compiler sources at [`d4cec6f`](https://github.com/david-arruga/atl-to-acg-lean/tree/d4cec6fb9cf0ec924fa125a518c27192d4a35412).
This revision bundles the 75 Lean files and Lake configuration of
[`ATL_LEAN` 2.0.1](https://github.com/david-arruga/atl-to-acg-lean/tree/31ef1fffcc6720a97671358d5d2b95c6891c4a09).
The compiler update changes comments and package metadata. All Lean expressions,
imports, toolchain and public dependency revisions are unchanged.

Lake builds the local copy. The [source manifest](provenance/source-manifest.json)
records its file hashes.
