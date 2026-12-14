import ATLExecutable

/-!
# Compiling coded ATL syntax

Normalization and occurrence allocation produce the symbolic program used by the model
checker. Erasing the counter recovers the compiler's value.
-/
namespace ATLWeakGames.InputCompiler

open ATLExecutable

variable {P CC : Type}

/-- Normalize a coded formula and allocate its signed program, returning the source-operation
count. -/
def compileTimed (f : Input P CC) : Program P CC × Nat :=
  let normalized := normalizeTimed f false
  let built := buildTimed normalized.1 (emptyStore P CC)
  let program : Program P CC := {
    store := built.1.store
    root := built.1.root
    root_bound := built.1.root_bound
    wellFormed := by
      change RowsWellFormed (buildTimed normalized.1 (emptyStore P CC)).1.store.rows
      rw [buildTimed_value]
      exact build_empty_wellFormed normalized.1 }
  (program, normalized.2 + built.2 + 1)

theorem compileTimed_value (f : Input P CC) :
    (compileTimed f).1 = compileInput f := by
  simp only [compileTimed, normalizeTimed_value, buildTimed_value, compileInput, compileProgram]

theorem compileTimed_cost (f : Input P CC) :
    (compileTimed f).2 = inputNodeCount f +
      2 * syntaxSize (normalizeInput f false) + temporalCount (normalizeInput f false) + 1 := by
  simp only [compileTimed, normalizeTimed_cost, buildTimed_cost, normalizeTimed_value,
    Nat.add_assoc]

/-- The compiler charges at most four units per input node and one fixed unit. -/
theorem compileTimed_linear (f : Input P CC) :
    (compileTimed f).2 ≤ 1 + 4 * inputNodeCount f := by
  rw [compileTimed_cost]
  have hn := normalizeInput_size f false
  have ht := temporalCount_le_size (normalizeInput f false)
  omega

end ATLWeakGames.InputCompiler
