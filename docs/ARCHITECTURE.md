# Architecture and proof interfaces

[Home](../README.md) · [Reading guide](READING_GUIDE.md) ·
[Module map](MODULE_MAP.md) · [Verification](VERIFY.md)

[`ConcreteInputDecision.runTimed`](../Lean/ATLWeakGames/ConcreteInputDecision.lean#L51-L56)
prepares the formula, model and labels once. The diagram follows the computed
values through a single call. The [module map](MODULE_MAP.md) lists the separate
import dependencies.

```mermaid
flowchart TD
  F["Typed formula"] --> C["InputCompiler"]
  R["Explicit transition rows"] --> M["ConcreteModel"]
  L["Dense label cells"] --> D["DenseInputTable"]
  C --> G["Concrete game and solver data"]
  M --> G
  D --> G
  G --> S["ConcreteDecision"]
  S --> B["Boolean and source counter"]
```

## Choosing an entry point

| Starting data | Entry | Scope of the counter |
| --- | --- | --- |
| Typed formula with masks, explicit transition rows, dense labels | [`ConcreteInputDecision.runTimed`](../Lean/ATLWeakGames/ConcreteInputDecision.lean#L51-L56) | Includes preparation of all three inputs, game construction, solving and final lookup |
| Typed formula with coalition codes, a supplied listing, dense labels | [`LabelInputDecision.runTimed`](../Lean/ATLWeakGames/LabelInputDecision.lean#L44) | Includes label preparation and uses the supplied model operations |
| Typed formula with coalition codes, a supplied listing and a label reader | [`InputDecision.runTimed`](../Lean/ATLWeakGames/InputDecision.lean#L18) | Charges model operations and label queries at the declared prices |
| Prepared game, metadata, predecessors and degrees | [`ConcreteDecision.runTimed`](../Lean/ATLWeakGames/ConcreteDecision.lean#L104-L110) | Solves the game and reads the initial answer |

The [main result](MAIN_RESULT.md#quantified-input-contract) concerns the first
row. The mathematical CGS and the representation proofs connect the data to
the semantics. They supply neither a winning region nor a satisfying strategy.

## Source areas

| Area in the module map | Question | Start in Lean |
| --- | --- | --- |
| [Semantics, ranks and acceptance](MODULE_MAP.md#semantics-ranks-and-acceptance) | Why does the Büchi objective reduce to a weak objective? | [`OriginWeakGame.origin_objective_iff_weak`](../Lean/ATLWeakGames/OriginWeakGame.lean#L54) |
| [Reference indexed construction](MODULE_MAP.md#reference-indexed-construction) | Why does the indexed game test acceptance? | [`ConstructedWeakGame.initial_win_iff_accepts`](../Lean/ATLWeakGames/ConstructedWeakGame.lean#L138) |
| [Attractors and solving](MODULE_MAP.md#attractors-and-solving) | How do successive phases establish winning regions? | [`LabelledWinning.phases_winning`](../Lean/ATLWeakGames/LabelledWinning.lean#L46) |
| [Earlier input interfaces](MODULE_MAP.md#earlier-input-interfaces) | What if the model listing is supplied? | [`LabelInputDecision.correct_cost`](../Lean/ATLWeakGames/LabelInputDecision.lean#L105) |
| [Explicit model representation](MODULE_MAP.md#explicit-model-representation) | How are joint actions connected to transition rows? | [`TransitionDirectoryCGS.Represents`](../Lean/ATLWeakGames/TransitionDirectoryCGS.lean#L15-L20) |
| [Concrete construction and final composition](MODULE_MAP.md#concrete-construction-and-final-composition) | Which theorem combines correctness and cost? | [`ConcreteInputDecision.correct_cost`](../Lean/ATLWeakGames/ConcreteInputDecision.lean#L145) |

## Why both reference and concrete constructions appear

The reference construction gives mathematical names to positions and legal
moves. The concrete construction addresses them using arrays and integer
indices. Three correspondences show how to read across these representations.

- [`ConcreteVertices.verticesTimed_erasure`](../Lean/ATLWeakGames/ConcreteVertices.lean#L222) recovers the ordered list of reference vertices.
- [`ConcreteEdges.prepareTimed_correspondence`](../Lean/ATLWeakGames/ConcreteEdges.lean#L235) identifies the emitted edges with legal steps.
- [`ConcreteDecision.runTimed_refines`](../Lean/ATLWeakGames/ConcreteDecision.lean#L113) proves equality of the Boolean and counter for the two solvers on corresponding prepared data.

The last equality concerns the solver. Construction costs are bounded
separately for the [concrete procedure](MAIN_RESULT.md#size-and-cost-evidence).

## Dependency and verification boundaries

Lake uses the [bundled compiler](../PROVENANCE.md#bundled-compiler) under
`vendor/ATL_LEAN`. Its 75 Lean files include the definitions of
[concurrent game structures](../vendor/ATL_LEAN/Lean/CGS.lean#L21-L26),
[ATL satisfaction](../vendor/ATL_LEAN/Lean/ATL.lean#L290-L310)
and the [compiler theorem](../vendor/ATL_LEAN/Lean/ATLCompilation.lean#L3208-L3211).

The [library entry](../Lean/ATLWeakGames.lean) imports all 120 proof modules.
The [inspection entry](../Lean/Verification/Results.lean#L4121-L4128) asks
Lean for signatures and axiom dependencies. The [verification guide](VERIFY.md)
explains how the checks use these files and the [claim map](MAIN_RESULT_CLAIMS.json).
