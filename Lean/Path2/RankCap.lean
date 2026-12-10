import Path2.OriginMetadata

/-! One counted scan of the actual rank array. The cached Program row count
is the loop bound. Formula reconstruction and a supplied rank maximum are
absent from the computation. Array reads and fixed-word max use explicit
prices. Arbitrary Programs may have large ranks; bit costs remain separate. -/
namespace Path2.RankCap

open ATLExecutable IndexedRank ProgramRank

def scanUnit (m : IndexedProgram.ArrayPrices) : Nat := m.read + 8

def scanTimed (m : IndexedProgram.ArrayPrices) (a : Array Cell) : Nat → Nat × Nat
  | 0 => (0, 1)
  | k + 1 =>
      let r := scanTimed m a k
      (max r.1 (readCell a k).rank, r.2 + scanUnit m)

theorem scanTimed_cost (m : IndexedProgram.ArrayPrices) (a : Array Cell) (k : Nat) :
    (scanTimed m a k).2 = 1 + scanUnit m * k := by
  induction k with
  | zero => simp [scanTimed]
  | succ k ih => simp only [scanTimed, ih, Nat.mul_add, Nat.mul_one]; omega

theorem scanTimed_covers (m : IndexedProgram.ArrayPrices) (a : Array Cell)
    (k i : Nat) (hi : i < k) : (readCell a i).rank ≤ (scanTimed m a k).1 := by
  induction k with
  | zero => omega
  | succ k ih =>
      change (readCell a i).rank ≤ max (scanTimed m a k).1 (readCell a k).rank
      by_cases he : i = k
      · subst i; exact Nat.le_max_right _ _
      · exact (ih (by omega)).trans (Nat.le_max_left _ _)

theorem scanTimed_le (m : IndexedProgram.ArrayPrices) (a : Array Cell) (k cap : Nat)
    (h : ∀ i, i < k → (readCell a i).rank ≤ cap) : (scanTimed m a k).1 ≤ cap := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
      change max (scanTimed m a k).1 (readCell a k).rank ≤ cap
      exact max_le (ih (fun i hi => h i (by omega))) (h k (by omega))

variable {P Agt : Type} {p : Program P (CoalitionCode Agt)}

theorem cell_rank (t : IndexedRank.Table decodeCoal p) (q : ProgramState p) :
    (readCell t.data q.1.val).rank = programRank p q := by
  have h := congrArg Prod.fst (IndexedRank.query_spec t q)
  simpa only [IndexedRank.query, readCell, programRank,
    Array.getElem?_eq_getElem (by rw [t.size_ok]; exact q.1.isLt), Option.getD_some] using h

def capTimed (m : IndexedProgram.ArrayPrices) (t : IndexedRank.Table decodeCoal p) : Nat × Nat :=
  scanTimed m t.data p.store.next

theorem capTimed_covers (m : IndexedProgram.ArrayPrices) (t : IndexedRank.Table decodeCoal p)
    (q : ProgramState p) : programRank p q ≤ (capTimed m t).1 := by
  rw [← cell_rank t q]
  exact scanTimed_covers m t.data p.store.next q.1.val q.1.isLt

theorem capTimed_le (m : IndexedProgram.ArrayPrices) (t : IndexedRank.Table decodeCoal p)
    (cap : Nat) (h : ∀ q, programRank p q ≤ cap) : (capTimed m t).1 ≤ cap := by
  apply scanTimed_le
  intro i hi
  rw [cell_rank t (⟨i, hi⟩, false)]
  exact h _

theorem capTimed_cost (m : IndexedProgram.ArrayPrices) (t : IndexedRank.Table decodeCoal p) :
    (capTimed m t).2 = 1 + scanUnit m * p.store.next := scanTimed_cost _ _ _

theorem compiled_capTimed_bound [Fintype Agt] [DecidableEq Agt] (m : IndexedProgram.ArrayPrices)
    (f : Input P (CoalitionCode Agt)) (t : IndexedRank.Table decodeCoal (compileInput f)) :
    (capTimed m t).1 ≤ inputNodeCount f + 1 :=
  capTimed_le m t _ (compiled_program_rank_bound f)

end Path2.RankCap
