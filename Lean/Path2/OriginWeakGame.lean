import Path2.OriginGame

/-!
The weak objective on the SAME valid origin arena as its Buchi game.

Priorities are those already proved in Colouring/OriginArena. Under a rank
cap they are bounded and nondecreasing on legal plays, so the weak objective
is eventual constancy at an even priority. All strategy transfers below keep
the strategy itself: no determinacy or change of graph is needed.

This layer is semantic. It supplies neither an enumerated weak-game solver
nor output-cardinality/construction-cost bounds for the concrete vertex type.
-/
namespace Path2
namespace OriginWeakGame

open ATLExecutable ACGExecutableTransition ACGFiniteMoves
open OriginArena OriginGame ProgramRank

variable {P Agt S : Type}
variable (C : CGS P Agt S)
variable (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

def originPriority (letter : S → P → Bool) (cap : Nat)
    (v : OVertex C p letter) : Nat :=
  priority (programRank p) (programFlag p) cap (tag C p v.val)

def weakGame (letter : S → P → Bool) (cap : Nat) :
    Game (OVertex C p letter) where
  arena := originArena C p letter
  win := fun rho => EventuallyEven (fun n => originPriority C p letter cap (rho n))

theorem origin_priority_bound (letter : S → P → Bool) (cap : Nat)
    (v : OVertex C p letter) :
    originPriority C p letter cap v ≤ 2 * cap + 3 :=
  priority_bound (programRank p) (programFlag p) cap (tag C p v.val)

theorem origin_priority_nondecreasing (letter : S → P → Bool) (cap : Nat)
    (hbound : ∀ q : ProgramState p, programRank p q ≤ cap)
    {v w : OVertex C p letter} (he : (originArena C p letter).E v w) :
    originPriority C p letter cap v ≤ originPriority C p letter cap w :=
  priority_nondecreasing (programRank p) (programFlag p) cap hbound _ _
    (edge_ranked C p letter he)

/-- Every legal play has a limiting priority; this is what licenses the
eventually-constant presentation of the weak parity objective. -/
theorem legal_play_priority_stabilizes (letter : S → P → Bool) (cap : Nat)
    (hbound : ∀ q : ProgramState p, programRank p q ≤ cap)
    (rho : GamePlay (OVertex C p letter))
    (hrho : validPlay (originArena C p letter) rho) :
    ∃ k n, ∀ m, n ≤ m → originPriority C p letter cap (rho m) = k :=
  eventually_constant_of_bounded_monotone (2 * cap + 3) _
    (fun n => origin_priority_bound C p letter cap (rho n))
    (fun n => origin_priority_nondecreasing C p letter cap hbound (hrho n))

theorem origin_objective_iff_weak (letter : S → P → Bool) (cap : Nat)
    (hbound : ∀ q : ProgramState p, programRank p q ≤ cap)
    (rho : GamePlay (OVertex C p letter))
    (hrho : validPlay (originArena C p letter) rho) :
    (originGame C p letter).win rho ↔ (weakGame C p letter cap).win rho := by
  exact playwise_recolouring_origin C p letter cap hbound
    (fun n => (rho n).val) hrho

/-- A fixed positional Accept strategy is winning for one objective iff it
is winning for the other. The identical strategy is retained. -/
theorem winningStrategyAcc_iff (letter : S → P → Bool) (cap : Nat)
    (hbound : ∀ q : ProgramState p, programRank p q ≤ cap)
    (sigma : MemorylessStrategy (OVertex C p letter)) (v : OVertex C p letter) :
    WinningStrategyAcc (originGame C p letter) sigma v ↔
      WinningStrategyAcc (weakGame C p letter cap) sigma v := by
  constructor
  · rintro ⟨hsigma, hwin⟩
    refine ⟨hsigma, ?_⟩
    intro rho hrho
    exact (origin_objective_iff_weak C p letter cap hbound rho hrho.2.1).mp
      (hwin rho hrho)
  · rintro ⟨hsigma, hwin⟩
    refine ⟨hsigma, ?_⟩
    intro rho hrho
    exact (origin_objective_iff_weak C p letter cap hbound rho hrho.2.1).mpr
      (hwin rho hrho)

theorem winningStrategyRej_iff (letter : S → P → Bool) (cap : Nat)
    (hbound : ∀ q : ProgramState p, programRank p q ≤ cap)
    (tau : MemorylessStrategy (OVertex C p letter)) (v : OVertex C p letter) :
    WinningStrategyRej (originGame C p letter) tau v ↔
      WinningStrategyRej (weakGame C p letter cap) tau v := by
  constructor
  · rintro ⟨htau, hwin⟩
    refine ⟨htau, ?_⟩
    intro rho hrho heven
    exact hwin rho hrho
      ((origin_objective_iff_weak C p letter cap hbound rho hrho.2.1).mpr heven)
  · rintro ⟨htau, hwin⟩
    refine ⟨htau, ?_⟩
    intro rho hrho hbuchi
    exact hwin rho hrho
      ((origin_objective_iff_weak C p letter cap hbound rho hrho.2.1).mp hbuchi)

theorem historyWinningStrategyAcc_iff (letter : S → P → Bool) (cap : Nat)
    (hbound : ∀ q : ProgramState p, programRank p q ≤ cap)
    (sigma : HistoryStrategy (OVertex C p letter)) (v : OVertex C p letter) :
    HistoryWinningStrategyAcc (originGame C p letter) sigma v ↔
      HistoryWinningStrategyAcc (weakGame C p letter cap) sigma v := by
  constructor
  · rintro ⟨hsigma, hwin⟩
    refine ⟨hsigma, ?_⟩
    intro rho hrho
    exact (origin_objective_iff_weak C p letter cap hbound rho hrho.2.1).mp
      (hwin rho hrho)
  · rintro ⟨hsigma, hwin⟩
    refine ⟨hsigma, ?_⟩
    intro rho hrho
    exact (origin_objective_iff_weak C p letter cap hbound rho hrho.2.1).mpr
      (hwin rho hrho)

theorem historyWinningStrategyRej_iff (letter : S → P → Bool) (cap : Nat)
    (hbound : ∀ q : ProgramState p, programRank p q ≤ cap)
    (tau : HistoryStrategy (OVertex C p letter)) (v : OVertex C p letter) :
    HistoryWinningStrategyRej (originGame C p letter) tau v ↔
      HistoryWinningStrategyRej (weakGame C p letter cap) tau v := by
  constructor
  · rintro ⟨htau, hwin⟩
    refine ⟨htau, ?_⟩
    intro rho hrho heven
    exact hwin rho hrho
      ((origin_objective_iff_weak C p letter cap hbound rho hrho.2.1).mpr heven)
  · rintro ⟨htau, hwin⟩
    refine ⟨htau, ?_⟩
    intro rho hrho hbuchi
    exact hwin rho hrho
      ((origin_objective_iff_weak C p letter cap hbound rho hrho.2.1).mp hbuchi)

theorem origin_buchi_win_iff_weak_win (letter : S → P → Bool) (cap : Nat)
    (hbound : ∀ q : ProgramState p, programRank p q ≤ cap)
    (v : OVertex C p letter) :
    WinningRegionAcc (originGame C p letter) v ↔
      WinningRegionAcc (weakGame C p letter cap) v := by
  exact exists_congr (fun sigma => winningStrategyAcc_iff C p letter cap hbound sigma v)

theorem origin_buchi_rej_iff_weak_rej (letter : S → P → Bool) (cap : Nat)
    (hbound : ∀ q : ProgramState p, programRank p q ≤ cap)
    (v : OVertex C p letter) :
    WinningRegionRej (originGame C p letter) v ↔
      WinningRegionRej (weakGame C p letter cap) v := by
  exact exists_congr (fun tau => winningStrategyRej_iff C p letter cap hbound tau v)

/-- Coded-input specialization: the required cap is proved by ProgramRank,
not supplied as an assumption about the result of model checking. -/
theorem compiled_origin_buchi_win_iff_weak_win
    (f : Input P (CoalitionCode Agt)) (letter : S → P → Bool)
    (v : OVertex C (compileInput f) letter) :
    WinningRegionAcc (originGame C (compileInput f) letter) v ↔
      WinningRegionAcc
        (weakGame C (compileInput f) letter (inputNodeCount f + 1)) v :=
  origin_buchi_win_iff_weak_win C (compileInput f) letter
    (inputNodeCount f + 1) (compiled_program_rank_bound f) v

theorem compiled_origin_buchi_rej_iff_weak_rej
    (f : Input P (CoalitionCode Agt)) (letter : S → P → Bool)
    (v : OVertex C (compileInput f) letter) :
    WinningRegionRej (originGame C (compileInput f) letter) v ↔
      WinningRegionRej
        (weakGame C (compileInput f) letter (inputNodeCount f + 1)) v :=
  origin_buchi_rej_iff_weak_rej C (compileInput f) letter
    (inputNodeCount f + 1) (compiled_program_rank_bound f) v

theorem compiled_priority_bound
    (f : Input P (CoalitionCode Agt)) (letter : S → P → Bool)
    (v : OVertex C (compileInput f) letter) :
    originPriority C (compileInput f) letter (inputNodeCount f + 1) v ≤
      2 * inputNodeCount f + 5 := by
  have h := origin_priority_bound C (compileInput f) letter (inputNodeCount f + 1) v
  omega

theorem compiled_priority_nondecreasing
    (f : Input P (CoalitionCode Agt)) (letter : S → P → Bool)
    {v w : OVertex C (compileInput f) letter}
    (he : (originArena C (compileInput f) letter).E v w) :
    originPriority C (compileInput f) letter (inputNodeCount f + 1) v ≤
      originPriority C (compileInput f) letter (inputNodeCount f + 1) w :=
  origin_priority_nondecreasing C (compileInput f) letter (inputNodeCount f + 1)
    (compiled_program_rank_bound f) he

/-- Composition with the already checked global origin/shared correspondence.
This ends at PATH1's shared raw-vertex Buchi game, not yet at ATL satisfaction. -/
theorem compiled_shared_buchi_win_iff_weak_win
    (f : Input P (CoalitionCode Agt)) (letter : S → P → Bool)
    (v : OVertex C (compileInput f) letter) :
    WinningRegionAcc (sharedGame C (compileInput f) letter)
      (eraseValid C (compileInput f) letter v) ↔
    WinningRegionAcc
      (weakGame C (compileInput f) letter (inputNodeCount f + 1)) v :=
  (origin_shared_win_iff C (compileInput f) letter v).symm.trans
    (compiled_origin_buchi_win_iff_weak_win C f letter v)

end OriginWeakGame
end Path2
