import Path2.OriginGame
import ACGFiniteInitialIndex

/-!
Positional winning transport between PATH1's raw shared arena and its indexed
closed arena. The numbering is inverted only on enumerated vertices; every
legal successor is enumerated. Strategies outside that closed set use a legal
default move. No equality of the two vertex types is assumed.

The semantic bridge reuses PATH1's checked indexed correctness theorems.
Their solver bit is eliminated propositionally; this module neither runs that
solver nor establishes an efficient PATH2 constructor or execution bound.
-/
namespace Path2.SharedIndexedGame

open ATLExecutable ACGFiniteArena ACGFiniteEnumeration ACGFiniteAdjacency
open ACGFiniteInitialIndex OriginGame

variable {P Agt S : Type}
variable (C : CGS P Agt S) (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

abbrev indexedArena (E : Listing C) (letter : S → P → Bool) :=
  (adjacency C p E letter).toArena.toArena

def indexedBuchi (E : Listing C) (letter : S → P → Bool)
    (i : VertexIndex C p E letter) : Prop :=
  i ∈ BuchiSolver.Worklist.maskSet (buchiVector C p E letter)

def indexedGame (E : Listing C) (letter : S → P → Bool) :=
  buchiGame (indexedArena C p E letter) (indexedBuchi C p E letter)

/-- Total lookup; its fallback is never used on the closed enumerated arena. -/
def indexOf (E : Listing C) (letter : S → P → Bool) (v : SharedVertex C p) :
    VertexIndex C p E letter :=
  if hv : v ∈ vertexList C p E letter then
    ⟨(vertexList C p E letter).idxOf v, List.idxOf_lt_length_iff.mpr hv⟩
  else initialIndex C p E letter

theorem vertexAt_indexOf (E : Listing C) (letter : S → P → Bool)
    (v : SharedVertex C p) (hv : v ∈ vertexList C p E letter) :
    vertexAt C p E letter (indexOf C p E letter v) = v := by
  simp only [indexOf, dif_pos hv, vertexAt]
  exact List.idxOf_get (List.idxOf_lt_length_iff.mpr hv)

theorem indexOf_vertexAt (E : Listing C) (letter : S → P → Bool)
    (i : VertexIndex C p E letter) :
    indexOf C p E letter (vertexAt C p E letter i) = i := by
  simp only [indexOf, dif_pos (vertexAt_mem C p E letter i)]
  apply Fin.ext
  exact (vertexList_nodup C p E letter).idxOf_getElem i.val i.isLt

theorem indexed_owner_iff (E : Listing C) (letter : S → P → Bool)
    (i : VertexIndex C p E letter) :
    (indexedArena C p E letter).V_acc i ↔
      (sharedArena C p letter).V_acc (vertexAt C p E letter i) := by
  change (adjacency C p E letter).toArena.owner i = true ↔
    ownerAcc C p (vertexAt C p E letter i) = true
  rw [toArena_owner]

theorem indexed_edge_iff (E : Listing C) (letter : S → P → Bool)
    (i j : VertexIndex C p E letter) :
    (indexedArena C p E letter).E i j ↔
      (sharedArena C p letter).E
        (vertexAt C p E letter i) (vertexAt C p E letter j) :=
  mem_toArena_succ C p E letter i j

theorem indexed_buchi_iff (E : Listing C) (letter : S → P → Bool)
    (i : VertexIndex C p E letter) :
    indexedBuchi C p E letter i ↔ sharedBuchi C p (vertexAt C p E letter i) := by
  unfold indexedBuchi sharedBuchi
  rw [BuchiSolver.Worklist.mem_maskSet, buchiVector_get]

theorem indexed_play_buchi_iff (E : Listing C) (letter : S → P → Bool)
    (rho : GamePlay (VertexIndex C p E letter)) :
    (indexedGame C p E letter).win rho ↔
      (sharedGame C p letter).win (fun n => vertexAt C p E letter (rho n)) := by
  constructor
  · intro h n
    obtain ⟨m, hm, hb⟩ := h n
    exact ⟨m, hm, (indexed_buchi_iff C p E letter (rho m)).mp hb⟩
  · intro h n
    obtain ⟨m, hm, hb⟩ := h n
    exact ⟨m, hm, (indexed_buchi_iff C p E letter (rho m)).mpr hb⟩

def restrictStrategy (E : Listing C) (letter : S → P → Bool)
    (sigma : MemorylessStrategy (SharedVertex C p)) :
    MemorylessStrategy (VertexIndex C p E letter) :=
  fun i => indexOf C p E letter (sigma (vertexAt C p E letter i))

theorem restrictStrategy_spec (E : Listing C) (letter : S → P → Bool)
    (sigma : MemorylessStrategy (SharedVertex C p))
    (hsigma : validMemorylessStrategy
      (sharedArena C p letter) (sharedArena C p letter).V_acc sigma)
    (i : VertexIndex C p E letter) (hi : (indexedArena C p E letter).V_acc i) :
    vertexAt C p E letter (restrictStrategy C p E letter sigma i) =
      sigma (vertexAt C p E letter i) := by
  apply vertexAt_indexOf C p E letter
  exact successors_mem_vertexList C p E letter
    (hsigma _ ((indexed_owner_iff C p E letter i).mp hi))

theorem restrictStrategy_valid (E : Listing C) (letter : S → P → Bool)
    (sigma : MemorylessStrategy (SharedVertex C p))
    (hsigma : validMemorylessStrategy
      (sharedArena C p letter) (sharedArena C p letter).V_acc sigma) :
    validMemorylessStrategy (indexedArena C p E letter)
      (indexedArena C p E letter).V_acc (restrictStrategy C p E letter sigma) := by
  intro i hi
  apply (indexed_edge_iff C p E letter i _).mpr
  rw [restrictStrategy_spec C p E letter sigma hsigma i hi]
  exact hsigma _ ((indexed_owner_iff C p E letter i).mp hi)

theorem shared_win_implies_indexed_win (E : Listing C) (letter : S → P → Bool)
    (i : VertexIndex C p E letter)
    (hwin : WinningRegionAcc (sharedGame C p letter) (vertexAt C p E letter i)) :
    WinningRegionAcc (indexedGame C p E letter) i := by
  obtain ⟨sigma, hsigma⟩ := hwin
  refine ⟨restrictStrategy C p E letter sigma,
    restrictStrategy_valid C p E letter sigma hsigma.1, ?_⟩
  intro rho hrho
  apply (indexed_play_buchi_iff C p E letter rho).mpr
  apply hsigma.2
  refine ⟨by rw [hrho.1], ?_, ?_⟩
  · intro n
    exact (indexed_edge_iff C p E letter _ _).mp (hrho.2.1 n)
  · intro n ha
    have hi := (indexed_owner_iff C p E letter (rho n)).mpr ha
    change vertexAt C p E letter (rho (n + 1)) =
      sigma (vertexAt C p E letter (rho n))
    rw [hrho.2.2 n hi]
    exact restrictStrategy_spec C p E letter sigma hsigma.1 (rho n) hi

noncomputable def extendStrategy (E : Listing C) (letter : S → P → Bool)
    (sigma : MemorylessStrategy (VertexIndex C p E letter)) :
    MemorylessStrategy (SharedVertex C p) := by
  classical
  exact fun v => if v ∈ vertexList C p E letter then
    vertexAt C p E letter (sigma (indexOf C p E letter v))
  else defaultGameMove (sharedArena C p letter) v

theorem extendStrategy_valid (E : Listing C) (letter : S → P → Bool)
    (sigma : MemorylessStrategy (VertexIndex C p E letter))
    (hsigma : validMemorylessStrategy (indexedArena C p E letter)
      (indexedArena C p E letter).V_acc sigma) :
    validMemorylessStrategy (sharedArena C p letter)
      (sharedArena C p letter).V_acc (extendStrategy C p E letter sigma) := by
  intro v hv
  by_cases hm : v ∈ vertexList C p E letter
  · have hi : (indexedArena C p E letter).V_acc (indexOf C p E letter v) := by
      apply (indexed_owner_iff C p E letter _).mpr
      rwa [vertexAt_indexOf C p E letter v hm]
    have he := (indexed_edge_iff C p E letter _ _).mp (hsigma _ hi)
    simpa only [extendStrategy, if_pos hm, vertexAt_indexOf C p E letter v hm] using he
  · simp only [extendStrategy, if_neg hm]
    exact defaultGameMove_valid (sharedArena C p letter) (fun _ => True) v trivial

theorem shared_play_mem (E : Listing C) (letter : S → P → Bool)
    (rho : GamePlay (SharedVertex C p))
    (hstart : rho 0 ∈ vertexList C p E letter)
    (hvalid : validPlay (sharedArena C p letter) rho) :
    ∀ n, rho n ∈ vertexList C p E letter := by
  intro n
  cases n with
  | zero => exact hstart
  | succ n => exact successors_mem_vertexList C p E letter (hvalid n)

theorem indexed_win_implies_shared_win (E : Listing C) (letter : S → P → Bool)
    (i : VertexIndex C p E letter)
    (hwin : WinningRegionAcc (indexedGame C p E letter) i) :
    WinningRegionAcc (sharedGame C p letter) (vertexAt C p E letter i) := by
  obtain ⟨sigma, hsigma⟩ := hwin
  refine ⟨extendStrategy C p E letter sigma,
    extendStrategy_valid C p E letter sigma hsigma.1, ?_⟩
  intro rho hrho
  have hm : ∀ n, rho n ∈ vertexList C p E letter :=
    shared_play_mem C p E letter rho
      (by rw [hrho.1]; exact vertexAt_mem C p E letter i) hrho.2.1
  let eta : GamePlay (VertexIndex C p E letter) := fun n => indexOf C p E letter (rho n)
  have hdecode : ∀ n, vertexAt C p E letter (eta n) = rho n :=
    fun n => vertexAt_indexOf C p E letter (rho n) (hm n)
  have hzero : eta 0 = i := by
    dsimp [eta]
    rw [hrho.1, indexOf_vertexAt]
  have hcons : playConsistentAcc (indexedArena C p E letter) sigma eta := by
    constructor
    · intro n
      apply (indexed_edge_iff C p E letter _ _).mpr
      rw [hdecode n, hdecode (n + 1)]
      exact hrho.2.1 n
    · intro n ha
      have hraw : (sharedArena C p letter).V_acc (rho n) := by
        have h := (indexed_owner_iff C p E letter (eta n)).mp ha
        rwa [hdecode n] at h
      have hnext := hrho.2.2 n hraw
      have heq : rho (n + 1) = vertexAt C p E letter (sigma (eta n)) := by
        simpa only [extendStrategy, if_pos (hm n)] using hnext
      change indexOf C p E letter (rho (n + 1)) = sigma (eta n)
      rw [heq, indexOf_vertexAt]
  have hb := (indexed_play_buchi_iff C p E letter eta).mp
    (hsigma.2 eta ⟨hzero, hcons⟩)
  have hfun : (fun n => vertexAt C p E letter (eta n)) = rho := funext hdecode
  rwa [hfun] at hb

theorem indexed_shared_win_iff (E : Listing C) (letter : S → P → Bool)
    (i : VertexIndex C p E letter) :
    WinningRegionAcc (indexedGame C p E letter) i ↔
      WinningRegionAcc (sharedGame C p letter) (vertexAt C p E letter i) :=
  ⟨indexed_win_implies_shared_win C p E letter i,
    shared_win_implies_indexed_win C p E letter i⟩

/-- This is a propositional reuse of PATH1's proved solver characterization;
no solver execution or complexity bound is asserted. -/
theorem indexed_win_iff_semantic (E : Listing C) (letter : S → P → Bool)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a)
    (i : VertexIndex C p E letter) :
    WinningRegionAcc (indexedGame C p E letter) i ↔
      WinningRegionAcc (acgAcceptanceGame C (programACG decodeCoal flipCoal p))
        (decodeVertex C p (vertexAt C p E letter i)) :=
  ((BuchiSolver.Indexed.solveMask_regions
    (adjacency C p E letter) (buchiVector C p E letter) i).1).symm.trans
    (ACGFiniteSolverCorrectness.solveMask_true_iff_semantic_accept C p E letter hletter i)

theorem shared_initial_win_iff_accepts (E : Listing C) (letter : S → P → Bool)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a) :
    WinningRegionAcc (sharedGame C p letter) (initialVertex C p) ↔
      AcceptsCGS C (programACG decodeCoal flipCoal p) := by
  have h := indexed_shared_win_iff C p E letter (initialIndex C p E letter)
  rw [vertexAt_initialIndex] at h
  exact h.symm.trans
    (((BuchiSolver.Indexed.solveMask_regions
      (adjacency C p E letter) (buchiVector C p E letter)
      (initialIndex C p E letter)).1).symm.trans
      (solveMask_initialIndex_iff_accepts C p E letter hletter))

end Path2.SharedIndexedGame
