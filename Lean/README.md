# Lean sources

The source directory is `Lean/`, and the logical library target is `Path2`.

| Entry | Purpose |
| --- | --- |
| [Path2.lean](Path2.lean) | Aggregate import of all 120 proof modules |
| [Path2/ConcreteInputDecision.lean](Path2/ConcreteInputDecision.lean) | Complete typed-input decision and its correctness/cost results |
| [Path2/MaskProgram.lean](Path2/MaskProgram.lean) | Concrete-mask compilation and ACG acceptance meaning |
| [Verification/M1.lean](Verification/M1.lean) | Signatures and 1,356 selected axiom-dependency reports |

Use the [architecture overview](../docs/ARCHITECTURE.md) for the roles of the
layers, the [module map](../docs/MODULE_MAP.md) for every direct import, and the
[reading guide](../docs/READING_GUIDE.md) for the mathematical argument. The
[verification guide](../docs/VERIFY.md) gives the commands and their scope.

Physical filenames and logical imports are kept stable. `Origin*` modules
develop reference constructions, `Indexed*` modules provide indexed data and
operations, and `Concrete*` modules implement and relate the concrete route.
These are broad naming conventions, not disjoint dependency layers; consult
the actual imports in the module map.
