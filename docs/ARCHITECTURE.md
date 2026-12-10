# Architecture and proof interfaces

[Home](../README.md) · [Reading guide](READING_GUIDE.md) ·
[Module map](MODULE_MAP.md) · [Verification](VERIFY.md)

`Path2.ConcreteInputDecision.runTimed` is the complete finite decision entry.
Its implementation prepares three inputs once, reuses their returned data,
constructs the weak game and solver data, then reads the winning label at the
initial vertex. This diagram describes data flow, not Lean's full import graph.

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

The mathematical CGS and the representation premises remain in the API. They
relate the supplied tables to the system whose ATL semantics is being decided.
They do not supply a game, winner or satisfying strategy.

## Source areas

| Area | Role | Representative entry |
| --- | --- | --- |
| Semantics, ranks and acceptance | Connect the origin arena to ACG acceptance and the weak objective | [OriginWeakGame](../Lean/Path2/OriginWeakGame.lean) |
| Reference indexed construction | Enumerate and index positions, edges, metadata and solver data with correspondence proofs | [ConstructedWeakGame](../Lean/Path2/ConstructedWeakGame.lean) |
| Attractors and solving | Queue invariants, persistent phases, progress, both winning regions and aggregate work | [LabelledWinning](../Lean/Path2/LabelledWinning.lean) |
| Earlier input interfaces | Compose the compiler and supplied-model interfaces | [InputDecision](../Lean/Path2/InputDecision.lean) |
| Explicit model representation | Radices, joint moves, transition directories, coalition caches and adapters | [CoalitionViewDirectory](../Lean/Path2/CoalitionViewDirectory.lean) |
| Concrete construction and final composition | Retain actual masks/tables, refine the reference construction and close the input-to-answer counter | [ConcreteInputDecision](../Lean/Path2/ConcreteInputDecision.lean) |

The [module map](MODULE_MAP.md) groups all 120 modules under these areas and
lists imports read from their source files. Areas organize reading; they are
not a claim that imports only go between adjacent groups.

## Why both reference and concrete constructions appear

The reference layers express semantic positions, acceptance and useful
invariants. The concrete layers supply the actual stored objects and operations
used by the final entry. Correspondence theorems identify their behaviour and,
where stated, their counters. Removing a reference module merely because a
concrete counterpart exists can remove a dependency of the correctness proof.

Similarly, the earlier supplied-interface decision results have their own input
contracts. Their coefficients are not substituted for the final concrete-input
bound. [MAIN_RESULT.md](MAIN_RESULT.md) states that final contract and the
[claim map](MAIN_RESULT_CLAIMS.json) identifies the supporting declarations.

## Dependency and verification boundaries

The bundled compiler dependency, `ATL_LEAN`, supplies the CGS/ATL/ACG definitions,
compilation correctness and shared proof infrastructure. Its source is included in `vendor/ATL_LEAN`, identified by the source manifest,
and loaded as a local Lake dependency. No external checkout of that library is required. The principal semantic interfaces are
[`CGS.lean`](../vendor/ATL_LEAN/Lean/CGS.lean),
[`ATL.lean`](../vendor/ATL_LEAN/Lean/ATL.lean) and
[`ATLCompilation.lean`](../vendor/ATL_LEAN/Lean/ATLCompilation.lean).

The constructions in this repository relate that compiled automaton to an
indexed weak game, prepare the concrete input and graph data, and solve the
game. Shared proof results support semantic correspondences; the final
execution uses the constructor and solver described above. The
[module map](MODULE_MAP.md) lists the exact direct imports.
[VERIFY.md](VERIFY.md) records dependency access and reproduction requirements.

`Lean/Path2.lean` is the build entry. `Lean/Verification/M1.lean` is an inspection
entry, and the helper in `scripts/verify.py` checks the selected reports and
dependency pins. `scripts/check_package.py` checks source integrity, dependencies, navigation
and module coverage. These static checks do not verify Lean proofs. Their different success statuses are documented in
[VERIFY.md](VERIFY.md).

The repository contains no certified external parser, Python implementation or
measured backend-cost result. The source counter and proof-only strategy
witnesses have the scope stated in the result contract.
