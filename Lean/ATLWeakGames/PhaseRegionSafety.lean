import ATLWeakGames.RelativeAttractor
import ATLWeakGames.AttractorStrategies

/-!
# Exits from a phase region

A strategy may stay in its current region or enter an earlier region of the same player.
Controlling such exits gives the cumulative safety invariant.
-/
namespace ATLWeakGames.PhaseRegionSafety

variable {X : Type} (E : X → X → Prop) (owner : X → Bool)

def Guard (active : X → Prop) (W : Bool → X → Prop) : Prop :=
  ∀ i, active i → ∀ j, E i j → ¬ W (owner i) j

def ClosedFor (player : Bool) (W : X → Prop) : Prop :=
  ∀ i, W i →
    (owner i = player → ∃ j, E i j ∧ W j) ∧
    (owner i ≠ player → ∀ j, E i j → W j)

def Expand (W : Bool → X → Prop) (player : Bool) (R : X → Prop)
    (q : Bool) (i : X) : Prop := W q i ∨ (q = player ∧ R i)

theorem top_seed_stable (active : X → Prop) (colour : X → Nat) (k : Nat)
    (hm : ∀ i j, E i j → colour i ≤ colour j)
    (hb : ∀ i, active i → colour i < k + 1)
    (seeds : List X) (hs : ∀ i, i ∈ seeds ↔ colour i = k)
    (i : X) (hi : i ∈ seeds) (j : X) (he : E i j) (ha : active j) : j ∈ seeds := by
  apply (hs j).mpr
  have hci := (hs i).mp hi
  have hle := hm i j he
  have hlt := hb j ha
  omega

theorem guard_after (active : X → Prop) (W : Bool → X → Prop)
    (hg : Guard E owner active W) (player : Bool) (seeds : List X) :
    Guard E owner
      (fun i => active i ∧ ¬ RelativeAttractor.Region E owner player active seeds i)
      (Expand W player (RelativeAttractor.Region E owner player active seeds)) := by
  intro i hi j he hj
  rcases hj with hw | ⟨ho, hr⟩
  · exact hg i hi.1 j he hw
  · exact hi.2 (RelativeAttractor.region_closed E owner player active seeds i
      ⟨hi.1, Or.inl ⟨ho, j, he,
        RelativeAttractor.region_active E owner player active seeds j hr, hr⟩⟩)

theorem opponent_exit (active : X → Prop) (W : Bool → X → Prop)
    (hc : ∀ i, ¬ active i → ∃ q, W q i) (hg : Guard E owner active W)
    (player : Bool) (i : X) (hi : active i) (ho : owner i ≠ player)
    (j : X) (he : E i j) (hj : ¬ active j) : W player j := by
  obtain ⟨q, hq⟩ := hc j hj
  have hn : q ≠ owner i := by
    intro h
    exact hg i hi j he (h ▸ hq)
  have hqp : q = player := by
    cases q <;> cases hp : player <;> cases hx : owner i <;> simp_all
  exact hqp ▸ hq

theorem relative_owned_successor (active : X → Prop) (player : Bool) (seeds : List X)
    (ht : ∀ i, active i → ∃ j, E i j ∧ active j)
    (hs : ∀ i, i ∈ seeds → ∀ j, E i j → active j → j ∈ seeds)
    (i : X) (hi : RelativeAttractor.Region E owner player active seeds i)
    (ho : owner i = player) :
    ∃ j, E i j ∧ RelativeAttractor.Region E owner player active seeds j := by
  rcases (RelativeAttractor.region_unfold E owner player active seeds i).mp hi with hseed | hp
  · obtain ⟨j, he, ha⟩ := ht i hseed.2
    exact ⟨j, he, RelativeAttractor.region_seed E owner player active seeds j
      (hs i hseed.1 j he ha) ha⟩
  · rcases hp.2 with ⟨_, j, he, _, hr⟩ | ⟨hn, _⟩
    · exact ⟨j, he, hr⟩
    · exact (hn ho).elim

theorem relative_opponent_successor (active : X → Prop) (player : Bool) (seeds : List X)
    (hs : ∀ i, i ∈ seeds → ∀ j, E i j → active j → j ∈ seeds)
    (i : X) (hi : RelativeAttractor.Region E owner player active seeds i)
    (ho : owner i ≠ player) (j : X) (he : E i j) (ha : active j) :
    RelativeAttractor.Region E owner player active seeds j := by
  rcases (RelativeAttractor.region_unfold E owner player active seeds i).mp hi with hseed | hp
  · exact RelativeAttractor.region_seed E owner player active seeds j
      (hs i hseed.1 j he ha) ha
  · rcases hp.2 with ⟨hh, _⟩ | ⟨_, hall⟩
    · exact (ho hh).elim
    · exact hall j he ha

theorem expanded_closed (active : X → Prop) (W : Bool → X → Prop)
    (hc : ∀ i, ¬ active i → ∃ q, W q i) (hg : Guard E owner active W)
    (hw : ∀ q, ClosedFor E owner q (W q)) (player : Bool) (seeds : List X)
    (ht : ∀ i, active i → ∃ j, E i j ∧ active j)
    (hs : ∀ i, i ∈ seeds → ∀ j, E i j → active j → j ∈ seeds) :
    ∀ q, ClosedFor E owner q
      (Expand W player (RelativeAttractor.Region E owner player active seeds) q) := by
  classical
  intro q i hi
  rcases hi with hi | ⟨hq, hi⟩
  · refine ⟨?_, ?_⟩
    · intro ho
      obtain ⟨j, he, hj⟩ := (hw q i hi).1 ho
      exact ⟨j, he, Or.inl hj⟩
    · intro ho j he
      exact Or.inl ((hw q i hi).2 ho j he)
  · subst q
    refine ⟨?_, ?_⟩
    · intro ho
      obtain ⟨j, he, hj⟩ := relative_owned_successor E owner active player seeds ht hs i hi ho
      exact ⟨j, he, Or.inr ⟨rfl, hj⟩⟩
    · intro ho j he
      by_cases ha : active j
      · exact Or.inr ⟨rfl, relative_opponent_successor E owner active player
          seeds hs i hi ho j he ha⟩
      · exact Or.inl (opponent_exit E owner active W hc hg player i
          (RelativeAttractor.region_active E owner player active seeds i hi) ho j he ha)

theorem follows_stays (player : Bool) (W : X → Prop) (hw : ClosedFor E owner player W)
    (sigma : X → X) (hs : ∀ i, W i → owner i = player → W (sigma i))
    (rho : Nat → X) (hf : AttractorStrategies.Follows E owner player sigma rho)
    (hi : W (rho 0)) : ∀ k, W (rho k) := by
  intro k
  induction k with
  | zero => exact hi
  | succ k ih =>
      by_cases ho : owner (rho k) = player
      · rw [hf.2 k ho]
        exact hs _ ih ho
      · exact (hw _ ih).2 ho _ (hf.1 k)

theorem staying_strategy (player : Bool) (W : X → Prop) (hw : ClosedFor E owner player W)
    (ht : ∀ i, ∃ j, E i j) :
    ∃ sigma : X → X, (∀ i, E i (sigma i)) ∧
      ∀ rho, AttractorStrategies.Follows E owner player sigma rho → W (rho 0) →
        ∀ k, W (rho k) := by
  classical
  have hex : ∀ i, ∃ j, E i j ∧ (W i → owner i = player → W j) := by
    intro i
    by_cases hi : W i ∧ owner i = player
    · obtain ⟨j, he, hj⟩ := (hw i hi.1).1 hi.2
      exact ⟨j, he, fun _ _ => hj⟩
    · obtain ⟨j, he⟩ := ht i
      exact ⟨j, he, fun hW ho => (hi ⟨hW, ho⟩).elim⟩
  let sigma := fun i => Classical.choose (hex i)
  have hs : ∀ i, W i → owner i = player → W (sigma i) :=
    fun i => (Classical.choose_spec (hex i)).2
  exact ⟨sigma, fun i => (Classical.choose_spec (hex i)).1,
    fun rho hf hi => follows_stays E owner player W hw sigma hs rho hf hi⟩

theorem extension_follows (player : Bool) (W : X → Prop) (hw : ClosedFor E owner player W)
    (sigma extended : X → X) (hs : ∀ i, W i → owner i = player → W (sigma i))
    (he : ∀ i, W i → extended i = sigma i)
    (rho : Nat → X) (hf : AttractorStrategies.Follows E owner player extended rho)
    (hi : W (rho 0)) :
    AttractorStrategies.Follows E owner player sigma rho ∧ ∀ k, W (rho k) := by
  have hstay : ∀ i, W i → owner i = player → W (extended i) := by
    intro i hW ho
    rw [he i hW]
    exact hs i hW ho
  have hall := follows_stays E owner player W hw extended hstay rho hf hi
  exact ⟨⟨hf.1, fun k ho => (hf.2 k ho).trans (he _ (hall k))⟩, hall⟩

theorem extension_preserves_objective (player : Bool) (W : X → Prop)
    (hw : ClosedFor E owner player W) (sigma extended : X → X)
    (hs : ∀ i, W i → owner i = player → W (sigma i))
    (he : ∀ i, W i → extended i = sigma i) (win : (Nat → X) → Prop)
    (hwin : ∀ rho, AttractorStrategies.Follows E owner player sigma rho → W (rho 0) → win rho)
    (rho : Nat → X) (hf : AttractorStrategies.Follows E owner player extended rho)
    (hi : W (rho 0)) : win rho :=
  hwin rho (extension_follows E owner player W hw sigma extended hs he rho hf hi).1 hi

end ATLWeakGames.PhaseRegionSafety
