import ATLWeakGames.OriginGame

/-!
# From Büchi acceptance to a weak objective

Both objectives use the same legal plays. A rank cap bounds their nondecreasing priorities,
so each play has a limiting priority. Its parity characterizes the Büchi objective.
-/
namespace ATLWeakGames
namespace OriginWeakGame

open ATLExecutable ACGExecutableTransition ACGFiniteMoves
open OriginArena OriginGame ProgramRank

variable {P Agt S : Type}
variable (C : CGS P Agt S)
variable (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [DecidableEq S]

def originPriority (letter : S → P → Bool) (cap : Nat)
    (v : OVertex C p letter) : Nat :=
  priority (programRank p) (programFlag p) cap (tag C p v.val)

def weakGame (letter : S → P → Bool) (cap : Nat) :
    Game (OVertex C p letter) where
  arena := originArena C p letter
  win := fun rho => EventuallyEven (fun n => originPriority C p letter cap (rho n))

omit [DecidableEq S] in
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

/-- With a cap bounding all program ranks, priorities stabilize on every legal play. -/
theorem legal_play_priority_stabilizes (letter : S → P → Bool) (cap : Nat)
    (hbound : ∀ q : ProgramState p, programRank p q ≤ cap)
    (rho : GamePlay (OVertex C p letter))
    (hrho : validPlay (originArena C p letter) rho) :
    ∃ k n, ∀ m, n ≤ m → originPriority C p letter cap (rho m) = k :=
  eventually_constant_of_bounded_monotone (2 * cap + 3) _
    (fun n => origin_priority_bound C p letter cap (rho n))
    (fun n => origin_priority_nondecreasing C p letter cap hbound (hrho n))

/-- For a valid play and a sufficient rank cap, Büchi acceptance is equivalent to
stabilization at an even priority. -/
theorem origin_objective_iff_weak (letter : S → P → Bool) (cap : Nat)
    (hbound : ∀ q : ProgramState p, programRank p q ≤ cap)
    (rho : GamePlay (OVertex C p letter))
    (hrho : validPlay (originArena C p letter) rho) :
    (originGame C p letter).win rho ↔ (weakGame C p letter cap).win rho := by
  exact playwise_recolouring_origin C p letter cap hbound
    (fun n => (rho n).val) hrho

/-- With a sufficient cap, a fixed positional strategy for Accept wins the Büchi game
exactly when it wins the weak game from the same vertex. -/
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

/-- The rank bound for compiled programs supplies a sufficient cap. -/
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

omit [DecidableEq S] in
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

variable [Fintype S]

/-- For a compiled input on a finite CGS, Accept wins the weak game at `v` exactly
when Accept wins the shared Büchi game at the projection of `v`. -/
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
end ATLWeakGames
