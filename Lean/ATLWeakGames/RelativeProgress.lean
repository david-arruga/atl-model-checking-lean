import ATLWeakGames.RelativeAttractorRanks
import ATLWeakGames.PhaseRegionSafety

/-!
# Extending a positional strategy

The extension agrees with the given strategy on its inactive region. In the relative
attractor it decreases the rank until reaching a seed.
-/
namespace ATLWeakGames.RelativeProgress

open RelativeAttractor RelativeAttractorRanks

variable {X : Type} (E : X → X → Prop) (owner : X → Bool) (player : Bool)
variable (active : X → Prop) (seeds : List X)

def Progress (sigma : X → X) : Prop :=
  ∀ i, Region E owner player active seeds i → owner i = player →
    active (sigma i) ∧ Region E owner player active seeds (sigma i) ∧
      (i ∉ seeds → rank E owner player active seeds (sigma i) < rank E owner player active seeds i)

theorem extension_strategy (vertices : List X) (hv : ∀ i, i ∈ vertices)
    (ht : ∀ i, active i → ∃ j, E i j ∧ active j)
    (hseed : ∀ i, i ∈ seeds → ∀ j, E i j → active j → j ∈ seeds)
    (W : X → Prop) (hw : ∀ i, W i → ¬ active i)
    (old : X → X) (hlegal : ∀ i, E i (old i)) :
    ∃ sigma : X → X, (∀ i, E i (sigma i)) ∧
      (∀ i, W i → sigma i = old i) ∧ Progress E owner player active seeds sigma := by
  classical
  have hex : ∀ i, ∃ j, E i j ∧ (W i → j = old i) ∧
      (Region E owner player active seeds i → owner i = player →
        active j ∧ Region E owner player active seeds j ∧
          (i ∉ seeds → rank E owner player active seeds j <
            rank E owner player active seeds i)) := by
    intro i
    by_cases hW : W i
    · exact ⟨old i, hlegal i, fun _ => rfl, fun hi _ =>
        (hw i hW (region_active E owner player active seeds i hi)).elim⟩
    · by_cases hi : Region E owner player active seeds i ∧ owner i = player
      · by_cases hs : i ∈ seeds
        · obtain ⟨j, he, ha⟩ := ht i (region_active E owner player active seeds i hi.1)
          exact ⟨j, he, fun hh => (hW hh).elim, fun _ _ =>
            ⟨ha, region_seed E owner player active seeds j (hseed i hs j he ha) ha,
              fun hn => (hn hs).elim⟩⟩
        · have hd := rank_descent E owner player active seeds vertices hv i hi.1 hs
          rcases hd.2 with ⟨_, j, he, ha, hr, hlt⟩ | ⟨ho, _⟩
          · exact ⟨j, he, fun hh => (hW hh).elim, fun _ _ => ⟨ha, hr, fun _ => hlt⟩⟩
          · exact (ho hi.2).elim
      · exact ⟨old i, hlegal i, fun _ => rfl, fun hr ho => (hi ⟨hr, ho⟩).elim⟩
  exact ⟨fun i => Classical.choose (hex i),
    fun i => (Classical.choose_spec (hex i)).1,
    fun i => (Classical.choose_spec (hex i)).2.1,
    fun i => (Classical.choose_spec (hex i)).2.2⟩

theorem follows_descent (vertices : List X) (hv : ∀ i, i ∈ vertices)
    (sigma : X → X) (hs : Progress E owner player active seeds sigma)
    (rho : Nat → X) (hf : AttractorStrategies.Follows E owner player sigma rho) (k : Nat)
    (hi : Region E owner player active seeds (rho k)) (hn : rho k ∉ seeds)
    (ha : active (rho (k + 1))) :
    Region E owner player active seeds (rho (k + 1)) ∧
      rank E owner player active seeds (rho (k + 1)) <
        rank E owner player active seeds (rho k) := by
  by_cases ho : owner (rho k) = player
  · rw [hf.2 k ho]
    exact ⟨(hs _ hi ho).2.1, (hs _ hi ho).2.2 hn⟩
  · have hd := rank_descent E owner player active seeds vertices hv (rho k) hi hn
    rcases hd.2 with ⟨hh, _⟩ | ⟨_, hall⟩
    · exact (ho hh).elim
    · exact hall _ (hf.1 k) ha

theorem reaches_within_rank (vertices : List X) (hv : ∀ i, i ∈ vertices)
    (sigma : X → X) (hs : Progress E owner player active seeds sigma)
    (bound : Nat) (rho : Nat → X) (hf : AttractorStrategies.Follows E owner player sigma rho)
    (ha : ∀ k, active (rho k)) (hi : Region E owner player active seeds (rho 0))
    (hb : rank E owner player active seeds (rho 0) ≤ bound) :
    ∃ t, t ≤ bound ∧ rho t ∈ seeds := by
  classical
  induction bound generalizing rho with
  | zero =>
      have hr : rank E owner player active seeds (rho 0) = 0 := by omega
      have hl := rank_layer E owner player active seeds (rho 0)
        ((region_iff_layer E owner player active seeds vertices hv _).mp hi)
      rw [hr] at hl
      exact ⟨0, Nat.le_refl _, hl.1⟩
  | succ bound ih =>
      by_cases hn : rho 0 ∈ seeds
      · exact ⟨0, by omega, hn⟩
      · have hd := follows_descent E owner player active seeds vertices hv
          sigma hs rho hf 0 hi hn (ha 1)
        have hnext : rank E owner player active seeds (rho 1) ≤ bound := by
          have hlt : rank E owner player active seeds (rho 1) <
            rank E owner player active seeds (rho 0) := hd.2
          omega
        obtain ⟨t, ht, hm⟩ := ih (fun k => rho (k + 1))
          (AttractorStrategies.follows_tail E owner player sigma rho hf)
            (fun k => ha (k + 1)) hd.1 hnext
        exact ⟨t + 1, by omega, hm⟩

theorem seeds_forever
    (hseed : ∀ i, i ∈ seeds → ∀ j, E i j → active j → j ∈ seeds)
    (rho : Nat → X) (he : ∀ k, E (rho k) (rho (k + 1)))
    (ha : ∀ k, active (rho k)) (t : Nat) (ht : rho t ∈ seeds) :
    ∀ m, t ≤ m → rho m ∈ seeds := by
  have hall : ∀ d, rho (t + d) ∈ seeds := by
    intro d
    induction d with
    | zero => simpa only [Nat.add_zero] using ht
    | succ d ih =>
        simpa only [Nat.add_assoc] using hseed _ ih _ (he (t + d)) (ha (t + d + 1))
  intro m hm
  have heq : t + (m - t) = m := by omega
  simpa only [heq] using hall (m - t)

theorem follows_shift (sigma : X → X) (rho : Nat → X)
    (hf : AttractorStrategies.Follows E owner player sigma rho) (t : Nat) :
    AttractorStrategies.Follows E owner player sigma (fun k => rho (t + k)) := by
  constructor
  · intro k
    simpa only [Nat.add_assoc] using hf.1 (t + k)
  · intro k ho
    simpa only [Nat.add_assoc] using hf.2 (t + k) ho

end ATLWeakGames.RelativeProgress
