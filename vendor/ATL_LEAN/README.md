# ATL-to-ACG compiler library

David Arruga. This bundled library supplies concurrent game structures, ATL
semantics, ACG acceptance, the verified compiler and supporting game proofs.
Its source files are identical to the compiler distribution identified in
the [source provenance](../../PROVENANCE.md).

The main semantic results are `ATLCompilation.compile_correct` and
`ATLCompilation.compile_accepts_iff` in
[ATLCompilation.lean](Lean/ATLCompilation.lean). The executable representation
is developed in [ATLExecutable.lean](Lean/ATLExecutable.lean).

This is a Lake path dependency. No private repository, access token or original
Git history is needed to use it. Public Lean/mathlib dependencies retain their
exact committed revisions. The enclosing package checks these sources against
its source manifest before and after the proof check.

The bundled Lean sources and build configuration are licensed under
[Apache-2.0](LICENSE). See [NOTICE](NOTICE) for attribution.
