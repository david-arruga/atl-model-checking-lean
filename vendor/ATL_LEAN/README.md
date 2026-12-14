# ATL-to-ACG compiler library

David Arruga. This bundled library supplies concurrent game structures, ATL
semantics, ACG acceptance, the verified compiler and supporting game proofs.
Its source files are identical to the compiler distribution identified in
the [source provenance](../../PROVENANCE.md).

The main semantic results are `ATLCompilation.compile_correct` and
`ATLCompilation.compile_accepts_iff` in
[ATLCompilation.lean](Lean/ATLCompilation.lean). The executable representation
is developed in [ATLExecutable.lean](Lean/ATLExecutable.lean).

Lake loads the 72 compiler modules from this directory. The three files
in `Lean/Verification/` are separate inspection entry points. The enclosing
package checks the source manifest before and after verification.

The bundled Lean sources and build configuration are licensed under
[Apache-2.0](LICENSE). See [NOTICE](NOTICE) for attribution.
