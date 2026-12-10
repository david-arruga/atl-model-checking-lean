import Path2.OriginArena

/-!
Global game layer for the PATH2 origin-tagged arena.

The local projection theorems in OriginArena are turned here into actual total
Büchi arenas. A positional Accept win in PATH1's shared finite-vertex arena
lifts to a positional Accept win in the origin-tagged arena. The reverse
direction uses explicit history memory and PATH1's historical-to-positional
theorem. Both directions are proved here; the weak objective is a separate
layer in OriginWeakGame.
-/

namespace Path2
namespace OriginGame

open ATLExecutable ACGExecutableTransition ACGFiniteMoves
open OriginArena OriginArena.Projection

variable {P Agt S : Type}
variable (C : CGS P Agt S)
variable (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

abbrev SharedVertex := ACGFiniteArena.Vertex C p
abbrev OVertex (letter : S → P → Bool) :=
  {v : OriginArena.Vertex C p // OriginArena.Valid C p letter v}

def sharedArena (letter : S → P → Bool) : Arena (SharedVertex C p) where
  V_acc := fun v => ACGFiniteArena.ownerAcc C p v = true
  V_rej := fun v => ACGFiniteArena.ownerAcc C p v = false
  partition := by
    intro v
    cases h : ACGFiniteArena.ownerAcc C p v <;> simp [h]
  E := fun v w => w ∈ ACGFiniteArena.successors C p letter v
  total := ACGFiniteArena.successors_nonempty C p letter

def sharedBuchi (v : SharedVertex C p) : Prop :=
  ACGFiniteArena.buchiBit C p v = true

def sharedGame (letter : S → P → Bool) : Game (SharedVertex C p) :=
  buchiGame (sharedArena C p letter) (sharedBuchi C p)

def originArena (letter : S → P → Bool) : Arena (OVertex C p letter) where
  V_acc := fun v => OriginArena.ownerAcc C p v.val = true
  V_rej := fun v => OriginArena.ownerAcc C p v.val = false
  partition := by
    intro v
    cases h : OriginArena.ownerAcc C p v.val <;> simp [h]
  E := fun v w => OriginArena.Edge C p letter v.val w.val
  total := by
    intro v
    obtain ⟨w, hw⟩ := OriginArena.valid_has_successor C p letter v.val v.property
    exact ⟨⟨w, OriginArena.edge_target_valid C p letter hw⟩, hw⟩

def originBuchi (letter : S → P → Bool) (v : OVertex C p letter) : Prop :=
  OriginArena.originalMark C p v.val

def originGame (letter : S → P → Bool) : Game (OVertex C p letter) :=
  buchiGame (originArena C p letter) (originBuchi C p letter)

def eraseValid (letter : S → P → Bool) :
    OVertex C p letter → SharedVertex C p :=
  fun v => Projection.erase C p v.val

@[simp] theorem eraseValid_owner (letter : S → P → Bool)
    (v : OVertex C p letter) :
    (originArena C p letter).V_acc v ↔
      (sharedArena C p letter).V_acc (eraseValid C p letter v) := by
  change OriginArena.ownerAcc C p v.val = true ↔
    ACGFiniteArena.ownerAcc C p (Projection.erase C p v.val) = true
  rw [Projection.owner_erase C p v.val]

@[simp] theorem eraseValid_rej (letter : S → P → Bool)
    (v : OVertex C p letter) :
    (originArena C p letter).V_rej v ↔
      (sharedArena C p letter).V_rej (eraseValid C p letter v) := by
  change OriginArena.ownerAcc C p v.val = false ↔
    ACGFiniteArena.ownerAcc C p (Projection.erase C p v.val) = false
  rw [Projection.owner_erase C p v.val]

theorem eraseValid_edge (letter : S → P → Bool)
    {v w : OVertex C p letter}
    (h : (originArena C p letter).E v w) :
    (sharedArena C p letter).E
      (eraseValid C p letter v) (eraseValid C p letter w) :=
  Projection.edge_erase C p letter h

theorem eraseValid_buchi (letter : S → P → Bool)
    (v : OVertex C p letter) :
    originBuchi C p letter v ↔ sharedBuchi C p (eraseValid C p letter v) :=
  Projection.originalMark_erase_buchi C p v.val

/-- Every shared successor of an erased valid vertex lifts to a valid
origin-tagged successor. -/
theorem lift_shared_edge (letter : S → P → Bool)
    (v : OVertex C p letter) {z : SharedVertex C p}
    (hz : (sharedArena C p letter).E (eraseValid C p letter v) z) :
    ∃ w : OVertex C p letter,
      (originArena C p letter).E v w ∧ eraseValid C p letter w = z := by
  obtain ⟨w, he, hw⟩ :=
    Projection.successor_lift C p letter v.val v.property hz
  exact ⟨⟨w, OriginArena.edge_target_valid C p letter he⟩, he, hw⟩

/-- Version with an explicit legality hypothesis; this avoids encoding
strategy validity as data in the definition above. -/
noncomputable def liftSharedStrategyOf
    (letter : S → P → Bool)
    (sigma : MemorylessStrategy (SharedVertex C p))
    (hsigma : validMemorylessStrategy
      (sharedArena C p letter) (sharedArena C p letter).V_acc sigma) :
    MemorylessStrategy (OVertex C p letter) := by
  classical
  exact fun v =>
    if ha : (originArena C p letter).V_acc v then
      let hz : (sharedArena C p letter).E
          (eraseValid C p letter v) (sigma (eraseValid C p letter v)) :=
        hsigma _ ((eraseValid_owner C p letter v).mp ha)
      Classical.choose (lift_shared_edge C p letter v hz)
    else
      defaultGameMove (originArena C p letter) v

theorem liftSharedStrategyOf_spec
    (letter : S → P → Bool)
    (sigma : MemorylessStrategy (SharedVertex C p))
    (hsigma : validMemorylessStrategy
      (sharedArena C p letter) (sharedArena C p letter).V_acc sigma)
    (v : OVertex C p letter)
    (ha : (originArena C p letter).V_acc v) :
    (originArena C p letter).E v (liftSharedStrategyOf C p letter sigma hsigma v) ∧
      eraseValid C p letter (liftSharedStrategyOf C p letter sigma hsigma v) =
        sigma (eraseValid C p letter v) := by
  simp only [liftSharedStrategyOf, dif_pos ha]
  let hz : (sharedArena C p letter).E
      (eraseValid C p letter v) (sigma (eraseValid C p letter v)) :=
    hsigma _ ((eraseValid_owner C p letter v).mp ha)
  exact Classical.choose_spec (lift_shared_edge C p letter v hz)

theorem liftSharedStrategyOf_valid
    (letter : S → P → Bool)
    (sigma : MemorylessStrategy (SharedVertex C p))
    (hsigma : validMemorylessStrategy
      (sharedArena C p letter) (sharedArena C p letter).V_acc sigma) :
    validMemorylessStrategy
      (originArena C p letter) (originArena C p letter).V_acc
      (liftSharedStrategyOf C p letter sigma hsigma) := by
  intro v ha
  exact (liftSharedStrategyOf_spec C p letter sigma hsigma v ha).1

theorem erase_play_valid
    (letter : S → P → Bool) (rho : GamePlay (OVertex C p letter))
    (hvalid : validPlay (originArena C p letter) rho) :
    validPlay (sharedArena C p letter)
      (fun n => eraseValid C p letter (rho n)) := by
  intro n
  exact eraseValid_edge C p letter (hvalid n)

theorem erase_play_buchi_iff
    (letter : S → P → Bool) (rho : GamePlay (OVertex C p letter)) :
    buchiCondition (originBuchi C p letter) rho ↔
      buchiCondition (sharedBuchi C p)
        (fun n => eraseValid C p letter (rho n)) := by
  constructor
  · intro h n
    obtain ⟨m, hm, hF⟩ := h n
    exact ⟨m, hm, (eraseValid_buchi C p letter (rho m)).mp hF⟩
  · intro h n
    obtain ⟨m, hm, hF⟩ := h n
    exact ⟨m, hm, (eraseValid_buchi C p letter (rho m)).mpr hF⟩

theorem shared_win_implies_origin_win
    (letter : S → P → Bool) (v : OVertex C p letter)
    (hwin : WinningRegionAcc (sharedGame C p letter)
      (eraseValid C p letter v)) :
    WinningRegionAcc (originGame C p letter) v := by
  obtain ⟨sigma, hsigma⟩ := hwin
  let tau := liftSharedStrategyOf C p letter sigma hsigma.1
  refine ⟨tau, liftSharedStrategyOf_valid C p letter sigma hsigma.1, ?_⟩
  intro rho hrho
  let erho : GamePlay (SharedVertex C p) :=
    fun n => eraseValid C p letter (rho n)
  have hzero : erho 0 = eraseValid C p letter v := by
    simp only [erho, hrho.1]
  have hcons : playConsistentAcc (sharedArena C p letter) sigma erho := by
    constructor
    · exact erase_play_valid C p letter rho hrho.2.1
    · intro n ha
      have hoa : (originArena C p letter).V_acc (rho n) :=
        (eraseValid_owner C p letter (rho n)).mpr ha
      have horigin := hrho.2.2 n hoa
      have hspec := (liftSharedStrategyOf_spec C p letter sigma hsigma.1
        (rho n) hoa).2
      change eraseValid C p letter (rho (n + 1)) =
        sigma (eraseValid C p letter (rho n))
      rw [horigin]
      exact hspec
  have hb : buchiCondition (sharedBuchi C p) erho :=
    hsigma.2 erho ⟨hzero, hcons⟩
  exact (erase_play_buchi_iff C p letter rho).mpr hb


/-- PATH1's raw finite-vertex arena is finitely branching because every
successor set is represented by an actual Finset. -/
theorem shared_finitely_branching (letter : S → P → Bool) :
    (sharedArena C p letter).FinitelyBranching := by
  intro v
  change Finite {w : SharedVertex C p //
    w ∈ ACGFiniteArena.successors C p letter v}
  infer_instance

noncomputable def projectChoose
    (letter : S → P → Bool)
    (sigma : MemorylessStrategy (OVertex C p letter))
    (x : OVertex C p letter) (v : SharedVertex C p) : SharedVertex C p := by
  classical
  exact
  if hrel : eraseValid C p letter x = v then
    if ha : (originArena C p letter).V_acc x then
      eraseValid C p letter (sigma x)
    else
      defaultGameMove (sharedArena C p letter) v
  else
    defaultGameMove (sharedArena C p letter) v

noncomputable def projectStep
    (letter : S → P → Bool)
    (sigma : MemorylessStrategy (OVertex C p letter))
    (x : OVertex C p letter) (v w : SharedVertex C p) : OVertex C p letter := by
  classical
  exact
  if hrel : eraseValid C p letter x = v then
    if ha : (originArena C p letter).V_acc x then
      sigma x
    else if he : (sharedArena C p letter).E v w then
      Classical.choose (lift_shared_edge C p letter x (by
        simpa only [hrel] using he))
    else
      x
  else
    x

theorem projectChoose_eq
    (letter : S → P → Bool)
    (sigma : MemorylessStrategy (OVertex C p letter))
    (x : OVertex C p letter) (v : SharedVertex C p)
    (hrel : eraseValid C p letter x = v)
    (ha : (originArena C p letter).V_acc x) :
    projectChoose C p letter sigma x v =
      eraseValid C p letter (sigma x) := by
  have hv : (sharedArena C p letter).V_acc v := by
    have he := (eraseValid_owner C p letter x).mp ha
    simpa only [hrel] using he
  simp [projectChoose, hrel, hv]

theorem projectChoose_legal
    (letter : S → P → Bool)
    (sigma : MemorylessStrategy (OVertex C p letter))
    (hsigma : validMemorylessStrategy
      (originArena C p letter) (originArena C p letter).V_acc sigma)
    (x : OVertex C p letter) (v : SharedVertex C p)
    (hv : (sharedArena C p letter).V_acc v) :
    (sharedArena C p letter).E v (projectChoose C p letter sigma x v) := by
  by_cases hrel : eraseValid C p letter x = v
  · have ha : (originArena C p letter).V_acc x := by
      apply (eraseValid_owner C p letter x).mpr
      simpa only [hrel] using hv
    rw [projectChoose_eq C p letter sigma x v hrel ha]
    have he := eraseValid_edge C p letter (hsigma x ha)
    simpa only [hrel] using he
  · simp only [projectChoose, dif_neg hrel]
    exact defaultGameMove_valid (sharedArena C p letter) (fun _ => True) v trivial

theorem projectStep_acc
    (letter : S → P → Bool)
    (sigma : MemorylessStrategy (OVertex C p letter))
    (x : OVertex C p letter) (v w : SharedVertex C p)
    (hrel : eraseValid C p letter x = v)
    (ha : (originArena C p letter).V_acc x) :
    projectStep C p letter sigma x v w = sigma x := by
  have hv : (sharedArena C p letter).V_acc v := by
    have he := (eraseValid_owner C p letter x).mp ha
    simpa only [hrel] using he
  simp [projectStep, hrel, hv]

theorem projectStep_rej_spec
    (letter : S → P → Bool)
    (sigma : MemorylessStrategy (OVertex C p letter))
    (x : OVertex C p letter) (v w : SharedVertex C p)
    (hrel : eraseValid C p letter x = v)
    (hr : (sharedArena C p letter).V_rej v)
    (he : (sharedArena C p letter).E v w) :
    (originArena C p letter).E x (projectStep C p letter sigma x v w) ∧
      eraseValid C p letter (projectStep C p letter sigma x v w) = w := by
  have hor : (originArena C p letter).V_rej x := by
    apply (eraseValid_rej C p letter x).mpr
    simpa only [hrel] using hr
  have hna : ¬ (originArena C p letter).V_acc x :=
    fun ha => arena_owners_disjoint (originArena C p letter) x ⟨ha, hor⟩
  have hnva : ¬ (sharedArena C p letter).V_acc v :=
    fun ha => arena_owners_disjoint (sharedArena C p letter) v ⟨ha, hr⟩
  have helift : (sharedArena C p letter).E
      (eraseValid C p letter x) w := by
    simpa only [hrel] using he
  have hs := Classical.choose_spec (lift_shared_edge C p letter x helift)
  simpa [projectStep, hrel, hna, hnva, he] using hs

noncomputable def projectHistoryStrategy
    (letter : S → P → Bool)
    (sigma : MemorylessStrategy (OVertex C p letter))
    (start : OVertex C p letter) : HistoryStrategy (SharedVertex C p) :=
  GameMemory.strategy
    (projectStep C p letter sigma) start
    (projectChoose C p letter sigma)

theorem projectHistoryStrategy_valid
    (letter : S → P → Bool)
    (sigma : MemorylessStrategy (OVertex C p letter))
    (hsigma : validMemorylessStrategy
      (originArena C p letter) (originArena C p letter).V_acc sigma)
    (start : OVertex C p letter) :
    validHistoryStrategy
      (sharedArena C p letter) (sharedArena C p letter).V_acc
      (projectHistoryStrategy C p letter sigma start) := by
  exact GameMemory.strategy_valid
    (sharedArena C p letter)
    (projectStep C p letter sigma) start
    (projectChoose C p letter sigma)
    (fun x v hv => projectChoose_legal C p letter sigma hsigma x v hv)

theorem projected_memory_relation
    (letter : S → P → Bool)
    (sigma : MemorylessStrategy (OVertex C p letter))
    (hsigma : validMemorylessStrategy
      (originArena C p letter) (originArena C p letter).V_acc sigma)
    (start : OVertex C p letter)
    (rho : GamePlay (SharedVertex C p))
    (hzero : rho 0 = eraseValid C p letter start)
    (hcons : historyPlayConsistent
      (sharedArena C p letter) (sharedArena C p letter).V_acc
      (projectHistoryStrategy C p letter sigma start) rho) :
    ∀ n, eraseValid C p letter
      (GameMemory.trace (projectStep C p letter sigma) start rho n) = rho n := by
  apply GameMemory.invariant
    (sharedArena C p letter)
    (projectStep C p letter sigma) start
    (projectChoose C p letter sigma)
    (fun x v => eraseValid C p letter x = v)
    (eraseValid C p letter start)
    rfl
  · intro x v hrel hv
    have ha : (originArena C p letter).V_acc x := by
      apply (eraseValid_owner C p letter x).mpr
      simpa only [hrel] using hv
    rw [projectStep_acc C p letter sigma x v
      (projectChoose C p letter sigma x v) hrel ha]
    rw [projectChoose_eq C p letter sigma x v hrel ha]
  · intro x v w hrel hr he
    exact (projectStep_rej_spec C p letter sigma x v w hrel hr he).2
  · exact hzero
  · exact hcons

theorem projected_trace_consistent
    (letter : S → P → Bool)
    (sigma : MemorylessStrategy (OVertex C p letter))
    (hsigma : validMemorylessStrategy
      (originArena C p letter) (originArena C p letter).V_acc sigma)
    (start : OVertex C p letter)
    (rho : GamePlay (SharedVertex C p))
    (hzero : rho 0 = eraseValid C p letter start)
    (hcons : historyPlayConsistent
      (sharedArena C p letter) (sharedArena C p letter).V_acc
      (projectHistoryStrategy C p letter sigma start) rho) :
    playConsistentAcc (originArena C p letter) sigma
      (GameMemory.trace (projectStep C p letter sigma) start rho) := by
  let eta : GamePlay (OVertex C p letter) :=
    GameMemory.trace (projectStep C p letter sigma) start rho
  have hrel : ∀ n, eraseValid C p letter (eta n) = rho n := by
    exact projected_memory_relation C p letter sigma hsigma start rho hzero hcons
  constructor
  · intro n
    rcases arena_owner_cases (originArena C p letter) (eta n) with ha | hr
    · have hnext : eta (n + 1) = sigma (eta n) := by
        change projectStep C p letter sigma (eta n) (rho n) (rho (n + 1)) =
          sigma (eta n)
        exact projectStep_acc C p letter sigma _ _ _ (hrel n) ha
      change (originArena C p letter).E (eta n) (eta (n + 1))
      rw [hnext]
      exact hsigma _ ha
    · have hsr : (sharedArena C p letter).V_rej (rho n) := by
        have h := (eraseValid_rej C p letter (eta n)).mp hr
        simpa only [hrel n] using h
      have hs := projectStep_rej_spec C p letter sigma
        (eta n) (rho n) (rho (n + 1)) (hrel n) hsr (hcons.1 n)
      change (originArena C p letter).E (eta n)
        (projectStep C p letter sigma (eta n) (rho n) (rho (n + 1)))
      exact hs.1
  · intro n ha
    change projectStep C p letter sigma (eta n) (rho n) (rho (n + 1)) =
      sigma (eta n)
    exact projectStep_acc C p letter sigma _ _ _ (hrel n) ha

theorem origin_win_implies_shared_history
    (letter : S → P → Bool) (v : OVertex C p letter)
    (hwin : WinningRegionAcc (originGame C p letter) v) :
    BuchiProgress.HistoricalRegion
      (sharedArena C p letter) (sharedBuchi C p)
      (eraseValid C p letter v) := by
  obtain ⟨sigma, hsigma⟩ := hwin
  let tau := projectHistoryStrategy C p letter sigma v
  refine ⟨tau, projectHistoryStrategy_valid C p letter sigma hsigma.1 v, ?_⟩
  intro rho hrho
  have hrel := projected_memory_relation C p letter sigma hsigma.1
    v rho hrho.1 hrho.2
  let eta : GamePlay (OVertex C p letter) :=
    GameMemory.trace (projectStep C p letter sigma) v rho
  have heta : playConsistentAcc (originArena C p letter) sigma eta :=
    projected_trace_consistent C p letter sigma hsigma.1 v rho hrho.1 hrho.2
  have hb : buchiCondition (originBuchi C p letter) eta :=
    hsigma.2 eta ⟨rfl, heta⟩
  intro n
  obtain ⟨m, hm, hF⟩ := hb n
  refine ⟨m, hm, ?_⟩
  have hs := (eraseValid_buchi C p letter (eta m)).mp hF
  rw [← hrel m]
  exact hs

theorem origin_win_implies_shared_win
    (letter : S → P → Bool) (v : OVertex C p letter)
    (hwin : WinningRegionAcc (originGame C p letter) v) :
    WinningRegionAcc (sharedGame C p letter)
      (eraseValid C p letter v) := by
  have hh := origin_win_implies_shared_history C p letter v hwin
  exact (BuchiProgress.historical_iff_positional
    (sharedArena C p letter) (sharedBuchi C p)
    (shared_finitely_branching C p letter)
    (eraseValid C p letter v)).mp hh

theorem origin_shared_win_iff
    (letter : S → P → Bool) (v : OVertex C p letter) :
    WinningRegionAcc (originGame C p letter) v ↔
      WinningRegionAcc (sharedGame C p letter)
        (eraseValid C p letter v) := by
  constructor
  · exact origin_win_implies_shared_win C p letter v
  · exact shared_win_implies_origin_win C p letter v

end OriginGame
end Path2
