import ATLExecutable

/-! Counted normalization and occurrence compilation returning the actual
Program consumed by PATH2. The two inherited phases run once each. The
well-formedness certificate is proof-only; it does not run an uncounted build.
The source model charges one fixed setup/output unit and the existing unit
record-operation counters. Parsing and atom/coalition payload preparation are
supplied-input work. No separate symbolic transition table is emitted here. -/
namespace Path2.InputCompiler

open ATLExecutable

variable {P CC : Type}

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
  simp only [compileTimed, normalizeTimed_cost, buildTimed_cost, normalizeTimed_value, Nat.add_assoc]

theorem compileTimed_linear (f : Input P CC) :
    (compileTimed f).2 ≤ 1 + 4 * inputNodeCount f := by
  rw [compileTimed_cost]
  have hn := normalizeInput_size f false
  have ht := temporalCount_le_size (normalizeInput f false)
  omega

end Path2.InputCompiler
