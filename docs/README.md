# ATL model checking via weak games

[Project overview](../README.md) · [Main theorem](../Lean/ATLWeakGames/ConcreteInputDecision.lean#L145-L151) · [Check the proofs](VERIFY.md)

## Reading paths

| I want to… | Start here | Then follow |
| --- | --- | --- |
| See how a coalition wins | [Two states and one changed transition](READING_GUIDE.md#worked-example) | [Acceptance as a weak game](READING_GUIDE.md#2-acceptance-as-a-weak-game-objective) |
| Check the mathematical claim | [Input assumptions](MAIN_RESULT.md#quantified-input-contract) | [Theorem route](READING_GUIDE.md#7-a-short-theorem-route) |
| Audit complexity | [Size measures and explicit inequality](MAIN_RESULT.md#parameters-and-explicit-bound) | [Evidence for each stage](MAIN_RESULT.md#size-and-cost-evidence) |
| Read the implementation | [Data flow](ARCHITECTURE.md) | [Module map and direct imports](MODULE_MAP.md) |
| Reproduce the results | [Build and inspection](VERIFY.md#build-and-inspect-the-proofs) | [Transitive dependencies](VERIFY.md#checking-transitive-dependencies) |
| Update an existing import | [Migration from 1.0.0](../PROVENANCE.md#updating-imports-and-calls) | [Bundled compiler revision](../PROVENANCE.md#bundled-compiler) |

The [claim map](MAIN_RESULT_CLAIMS.json) records the Lean declarations, source
paths and axiom dependencies supporting the main results. For citation, use
the [software metadata](../CITATION.cff) and identify the exact revision.
