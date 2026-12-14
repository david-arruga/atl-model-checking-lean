import ATLWeakGames.IndexedSolverData

/-!
# Edge counts under transposition

The sum of predecessor-list lengths equals the outgoing edge count, including
multiplicities. This identity bounds propagation work in terms of the constructed graph.
-/
namespace ATLWeakGames.PredecessorMass

open IndexedAdjacency IndexedSolverData IndexedRowMass

theorem row_mass {n : Nat} (p : Prices) (src : Fin n) (xs : List Nat)
    (h : ∀ j ∈ xs, j < n) (d : Rows n) :
    mass (rowTimed p src xs h d).rows = mass d + xs.length := by
  induction xs generalizing d with
  | nil => simp [rowTimed]
  | cons j xs ih =>
      have ht : ∀ k ∈ xs, k < n := fun k hk => h k (by simp [hk])
      let i : Fin n := ⟨j, h j (by simp)⟩
      have hc := ih (h := ht) (d := push d i src.val)
      change mass (rowTimed p src xs ht (push d i src.val)).rows = _
      rw [hc, mass_push, List.length_cons]
      omega

theorem scan_mass {n : Nat} (p q : Prices) (d : Rows n) (hd : Bounded d)
    (k : Nat) (hk : k ≤ n) :
    mass (IndexedSolverData.scanTimed p q d hd k hk).1.predecessors = prefixMass d k := by
  induction k with
  | zero => simp [IndexedSolverData.scanTimed, mass_empty, prefix_zero]
  | succ k ih =>
      simp only [IndexedSolverData.scanTimed, row_mass, ih, prefix_succ d k (by omega)]

theorem prepare_mass {n : Nat} (p q : Prices) (d : Rows n) (hd : Bounded d) :
    mass (IndexedSolverData.prepareTimed p q d hd).1.predecessors = mass d := by
  simp only [IndexedSolverData.prepareTimed, scan_mass, prefix_full]

end ATLWeakGames.PredecessorMass
