import ATLWeakGames.RelativeProgress
import ATLWeakGames.Sequences

/-!
# Winning strategies for one priority phase

Relative attraction and region safety extend positional strategies to the new layer. The
winning objective uses the parity of the eventual constant priority.
-/
namespace ATLWeakGames.PhaseWinning

variable {X : Type} (E : X → X → Prop) (owner : X → Bool)

def EventuallyFor (colour : X → Nat) (player : Bool) (rho : Nat → X) : Prop :=
  ∃ k t, decide (k % 2 = 0) = player ∧ ∀ m, t ≤ m → colour (rho m) = k

def Dominion (colour : X → Nat) (player : Bool) (W : X → Prop) : Prop :=
  ∃ sigma : X → X, (∀ i, E i (sigma i)) ∧
    (∀ i, W i → owner i = player → W (sigma i)) ∧
    ∀ rho, AttractorStrategies.Follows E owner player sigma rho → W (rho 0) →
      EventuallyFor colour player rho

theorem eventuallyFor_true_iff (colour : X → Nat) (rho : Nat → X) :
    EventuallyFor colour true rho ↔ EventuallyEven (fun k => colour (rho k)) := by
  simp only [EventuallyFor, EventuallyEven, decide_eq_true_eq]

theorem eventuallyFor_false_not_even (colour : X → Nat) (rho : Nat → X)
    (h : EventuallyFor colour false rho) : ¬ EventuallyEven (fun k => colour (rho k)) := by
  rintro ⟨c, u, heven, hc⟩
  obtain ⟨k, t, hp, hk⟩ := h
  have heq : k = c := (hk (t + u) (by omega)).symm.trans (hc (t + u) (by omega))
  rw [heq] at hp
  simp [heven] at hp

theorem eventuallyFor_of_shift (colour : X → Nat) (player : Bool) (rho : Nat → X)
    (t : Nat) (h : EventuallyFor colour player (fun k => rho (t + k))) :
    EventuallyFor colour player rho := by
  obtain ⟨k, u, hp, hk⟩ := h
  refine ⟨k, t + u, hp, ?_⟩
  intro m hm
  have hle : u ≤ m - t := by omega
  have heq : t + (m - t) = m := by omega
  simpa only [heq] using hk (m - t) hle

theorem dominion_congr (colour : X → Nat) (player : Bool) (W Z : X → Prop)
    (he : ∀ i, W i ↔ Z i) (h : Dominion E owner colour player W) :
    Dominion E owner colour player Z := by
  obtain ⟨sigma, hl, hs, hw⟩ := h
  exact ⟨sigma, hl, fun i hi ho => (he _).mp (hs i ((he i).mpr hi) ho),
    fun rho hf hi => hw rho hf ((he _).mpr hi)⟩

theorem dominion_empty (colour : X → Nat) (player : Bool) (ht : ∀ i, ∃ j, E i j) :
    Dominion E owner colour player (fun _ => False) := by
  classical
  exact ⟨fun i => Classical.choose (ht i), fun i => Classical.choose_spec (ht i),
    fun _ hi _ => hi.elim, fun _ _ hi => hi.elim⟩

theorem expanded_dominion (colour : X → Nat) (active : X → Prop) (W : Bool → X → Prop)
    (vertices : List X) (hv : ∀ i, i ∈ vertices)
    (hc : ∀ i, ¬ active i → ∃ q, W q i) (hi : ∀ q i, W q i → ¬ active i)
    (hg : PhaseRegionSafety.Guard E owner active W)
    (hclosed : ∀ q, PhaseRegionSafety.ClosedFor E owner q (W q))
    (ht : ∀ i, active i → ∃ j, E i j ∧ active j)
    (player : Bool) (k : Nat) (seeds : List X)
    (hseed : ∀ i, i ∈ seeds ↔ colour i = k)
    (hstable : ∀ i, i ∈ seeds → ∀ j, E i j → active j → j ∈ seeds)
    (hparity : decide (k % 2 = 0) = player)
    (hw : Dominion E owner colour player (W player)) :
    Dominion E owner colour player
      (PhaseRegionSafety.Expand W player (RelativeAttractor.Region E owner
        player active seeds) player) := by
  classical
  obtain ⟨old, hlegal, hstay, hwin⟩ := hw
  obtain ⟨sigma, hl, hagree, hprogress⟩ := RelativeProgress.extension_strategy
    E owner player active seeds
    vertices hv ht hstable (W player) (hi player) old hlegal
  have hnew := PhaseRegionSafety.expanded_closed E owner active W hc hg hclosed
    player seeds ht hstable player
  have hs : ∀ i,
      PhaseRegionSafety.Expand W player (RelativeAttractor.Region E owner player
        active seeds) player i →
      owner i = player →
      PhaseRegionSafety.Expand W player (RelativeAttractor.Region E owner player
        active seeds) player (sigma i) := by
    intro i hr ho
    rcases hr with hW | ⟨_, hr⟩
    · rw [hagree i hW]
      exact Or.inl (hstay i hW ho)
    · exact Or.inr ⟨rfl, (hprogress i hr ho).2.1⟩
  refine ⟨sigma, hl, hs, ?_⟩
  intro rho hf hstart
  have hall := PhaseRegionSafety.follows_stays E owner player _ hnew sigma hs rho hf hstart
  by_cases hent : ∃ t, W player (rho t)
  · obtain ⟨t, ht⟩ := hent
    apply eventuallyFor_of_shift colour player rho t
    have hzero : W player ((fun k => rho (t + k)) 0) := by simpa only [Nat.add_zero] using ht
    have hfshift := RelativeProgress.follows_shift E owner player sigma rho hf t
    exact hwin _ (PhaseRegionSafety.extension_follows E owner player (W player) (hclosed player)
      old sigma hstay hagree _ hfshift hzero).1 hzero
  · have hreg : ∀ t, RelativeAttractor.Region E owner player active seeds (rho t) := by
      intro t
      rcases hall t with hW | ⟨_, hr⟩
      · exact (hent ⟨t, hW⟩).elim
      · exact hr
    have hactive : ∀ t, active (rho t) := fun t =>
      RelativeAttractor.region_active E owner player active seeds _ (hreg t)
    obtain ⟨t, _, hreach⟩ := RelativeProgress.reaches_within_rank E owner player active seeds
      vertices hv sigma hprogress _ rho hf hactive (hreg 0) (Nat.le_refl _)
    have hforever := RelativeProgress.seeds_forever E active seeds hstable rho hf.1 hactive t hreach
    exact ⟨k, t, hparity, fun m hm => (hseed _).mp (hforever m hm)⟩

theorem phase_dominions (colour : X → Nat) (active : X → Prop) (W : Bool → X → Prop)
    (vertices : List X) (hv : ∀ i, i ∈ vertices)
    (hc : ∀ i, ¬ active i → ∃ q, W q i) (hi : ∀ q i, W q i → ¬ active i)
    (hg : PhaseRegionSafety.Guard E owner active W)
    (hclosed : ∀ q, PhaseRegionSafety.ClosedFor E owner q (W q))
    (ht : ∀ i, active i → ∃ j, E i j ∧ active j)
    (player : Bool) (k : Nat) (seeds : List X)
    (hseed : ∀ i, i ∈ seeds ↔ colour i = k)
    (hstable : ∀ i, i ∈ seeds → ∀ j, E i j → active j → j ∈ seeds)
    (hparity : decide (k % 2 = 0) = player)
    (hw : ∀ q, Dominion E owner colour q (W q)) :
    ∀ q, Dominion E owner colour q
      (PhaseRegionSafety.Expand W player (RelativeAttractor.Region E owner
        player active seeds) q) := by
  intro q
  by_cases heq : q = player
  · subst q
    exact expanded_dominion E owner colour active W vertices hv hc hi hg hclosed ht player k seeds
      hseed hstable hparity (hw player)
  · apply dominion_congr E owner colour q (W q) _ _ (hw q)
    intro i
    constructor
    · exact Or.inl
    · rintro (hi | ⟨hqp, _⟩)
      · exact hi
      · exact (heq hqp).elim

end ATLWeakGames.PhaseWinning
