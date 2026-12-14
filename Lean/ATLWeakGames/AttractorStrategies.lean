import ATLWeakGames.AttractorRanks

/-!
# Reachability and avoidance

On a finite total arena, positional strategies witness reachability inside an attractor and
avoidance outside it.
-/
namespace ATLWeakGames.AttractorStrategies

open AttractorClosure AttractorRanks

variable {X : Type} (E : X → X → Prop) (owner : X → Bool) (player : Bool)
variable (seeds : List X)

def Follows (sigma : X → X) (rho : Nat → X) : Prop :=
  (∀ k, E (rho k) (rho (k + 1))) ∧
    ∀ k, owner (rho k) = player → rho (k + 1) = sigma (rho k)

theorem follows_tail (sigma : X → X) (rho : Nat → X)
    (h : Follows E owner player sigma rho) :
    Follows E owner player sigma (fun k => rho (k + 1)) :=
  ⟨fun k => h.1 (k + 1), fun k => h.2 (k + 1)⟩

theorem decreasing_strategy (vertices : List X) (hv : ∀ i, i ∈ vertices)
    (ht : ∀ i, ∃ j, E i j) :
    ∃ sigma : X → X, (∀ i, E i (sigma i)) ∧
      ∀ i, Region E owner player seeds i → i ∉ seeds → owner i = player →
        Region E owner player seeds (sigma i) ∧
          rank E owner player seeds (sigma i) < rank E owner player seeds i := by
  classical
  have hex : ∀ i, ∃ j, E i j ∧
      (Region E owner player seeds i → i ∉ seeds → owner i = player →
        Region E owner player seeds j ∧ rank E owner player seeds j <
          rank E owner player seeds i) := by
    intro i
    by_cases h : Region E owner player seeds i ∧ i ∉ seeds ∧ owner i = player
    · have hp := rank_descent E owner player seeds vertices hv i h.1 h.2.1
      rcases hp with ⟨_, j, he, hj⟩ | ⟨ho, _⟩
      · exact ⟨j, he, fun _ _ _ => hj⟩
      · exact (ho h.2.2).elim
    · obtain ⟨j, hj⟩ := ht i
      exact ⟨j, hj, fun hi hn ho => (h ⟨hi, hn, ho⟩).elim⟩
  exact ⟨fun i => Classical.choose (hex i),
    fun i => (Classical.choose_spec (hex i)).1,
    fun i => (Classical.choose_spec (hex i)).2⟩

theorem follows_descent (vertices : List X) (hv : ∀ i, i ∈ vertices)
    (sigma : X → X)
    (hs : ∀ i, Region E owner player seeds i → i ∉ seeds → owner i = player →
      Region E owner player seeds (sigma i) ∧
        rank E owner player seeds (sigma i) < rank E owner player seeds i)
    (rho : Nat → X) (hf : Follows E owner player sigma rho) (k : Nat)
    (hi : Region E owner player seeds (rho k)) (hn : rho k ∉ seeds) :
    Region E owner player seeds (rho (k + 1)) ∧
      rank E owner player seeds (rho (k + 1)) < rank E owner player seeds (rho k) := by
  by_cases ho : owner (rho k) = player
  · rw [hf.2 k ho]; exact hs _ hi hn ho
  · have hp := rank_descent E owner player seeds vertices hv (rho k) hi hn
    rcases hp with ⟨hh, _⟩ | ⟨_, hall⟩
    · exact (ho hh).elim
    · exact hall _ (hf.1 k)

theorem reaches_within_rank (vertices : List X) (hv : ∀ i, i ∈ vertices)
    (sigma : X → X)
    (hs : ∀ i, Region E owner player seeds i → i ∉ seeds → owner i = player →
      Region E owner player seeds (sigma i) ∧
        rank E owner player seeds (sigma i) < rank E owner player seeds i)
    (bound : Nat) (rho : Nat → X) (hf : Follows E owner player sigma rho)
    (hi : Region E owner player seeds (rho 0))
    (hb : rank E owner player seeds (rho 0) ≤ bound) :
    ∃ t, t ≤ bound ∧ rho t ∈ seeds ∧
      ∀ k, k ≤ t → Region E owner player seeds (rho k) := by
  classical
  induction bound generalizing rho with
  | zero =>
      have hr : rank E owner player seeds (rho 0) = 0 := by omega
      have hl := rank_layer E owner player seeds (rho 0)
        ((region_iff_layer E owner player seeds vertices hv _).mp hi)
      rw [hr] at hl
      refine ⟨0, Nat.le_refl _, hl, ?_⟩
      intro k hk
      have he : k = 0 := by omega
      simpa only [he] using hi
  | succ bound ih =>
      by_cases hn : rho 0 ∈ seeds
      · refine ⟨0, by omega, hn, ?_⟩
        intro k hk
        have he : k = 0 := by omega
        simpa only [he] using hi
      · have hd := follows_descent E owner player seeds vertices hv sigma hs rho hf 0 hi hn
        have hnext : rank E owner player seeds (rho 1) ≤ bound := by
          have hlt : rank E owner player seeds (rho 1) <
              rank E owner player seeds (rho 0) := hd.2
          omega
        obtain ⟨t, ht, hm, hreg⟩ := ih (fun k => rho (k + 1))
          (follows_tail E owner player sigma rho hf) hd.1 hnext
        refine ⟨t + 1, by omega, hm, ?_⟩
        intro k hk
        cases k with
        | zero => exact hi
        | succ k => exact hreg k (by omega)

theorem reachability_strategy (vertices : List X) (hv : ∀ i, i ∈ vertices)
    (ht : ∀ i, ∃ j, E i j) :
    ∃ sigma : X → X, (∀ i, E i (sigma i)) ∧
      ∀ rho, Follows E owner player sigma rho → Region E owner player seeds (rho 0) →
        ∃ t, t ≤ rank E owner player seeds (rho 0) ∧ rho t ∈ seeds ∧
          ∀ k, k ≤ t → Region E owner player seeds (rho k) := by
  obtain ⟨sigma, hlegal, hs⟩ := decreasing_strategy E owner player seeds vertices hv ht
  exact ⟨sigma, hlegal, fun rho hf hi =>
    reaches_within_rank E owner player seeds vertices hv sigma hs _ rho hf hi (Nat.le_refl _)⟩

theorem outside_seed (i : X) (hi : ¬ Region E owner player seeds i) : i ∉ seeds :=
  fun hs => hi (region_seed E owner player seeds i hs)

theorem outside_owned (i : X) (hi : ¬ Region E owner player seeds i)
    (ho : owner i = player) (j : X) (he : E i j) : ¬ Region E owner player seeds j :=
  fun hj => hi (region_closed E owner player seeds i (Or.inl ⟨ho, j, he, hj⟩))

theorem outside_opponent (i : X) (hi : ¬ Region E owner player seeds i)
    (ho : owner i ≠ player) : ∃ j, E i j ∧ ¬ Region E owner player seeds j := by
  classical
  by_contra h
  apply hi (region_closed E owner player seeds i (Or.inr ⟨ho, ?_⟩))
  intro j he
  by_contra hj
  exact h ⟨j, he, hj⟩

theorem outside_total (ht : ∀ i, ∃ j, E i j) (i : X)
    (hi : ¬ Region E owner player seeds i) :
    ∃ j, E i j ∧ ¬ Region E owner player seeds j := by
  by_cases ho : owner i = player
  · obtain ⟨j, he⟩ := ht i
    exact ⟨j, he, outside_owned E owner player seeds i hi ho j he⟩
  · exact outside_opponent E owner player seeds i hi ho

theorem avoidance_strategy (ht : ∀ i, ∃ j, E i j) :
    ∃ tau : X → X, (∀ i, E i (tau i)) ∧
      ∀ rho, Follows E owner (!player) tau rho → ¬ Region E owner player seeds (rho 0) →
        ∀ k, ¬ Region E owner player seeds (rho k) ∧ rho k ∉ seeds := by
  classical
  have hex : ∀ i, ∃ j, E i j ∧
      (¬ Region E owner player seeds i → ¬ Region E owner player seeds j) := by
    intro i
    by_cases hi : Region E owner player seeds i
    · obtain ⟨j, he⟩ := ht i
      exact ⟨j, he, fun hn => (hn hi).elim⟩
    · obtain ⟨j, he, hj⟩ := outside_total E owner player seeds ht i hi
      exact ⟨j, he, fun _ => hj⟩
  let tau := fun i => Classical.choose (hex i)
  have hlegal : ∀ i, E i (tau i) := fun i => (Classical.choose_spec (hex i)).1
  have hstay : ∀ i, ¬ Region E owner player seeds i → ¬ Region E owner player seeds (tau i) :=
    fun i => (Classical.choose_spec (hex i)).2
  refine ⟨tau, hlegal, ?_⟩
  intro rho hf hi k
  have hall : ∀ k, ¬ Region E owner player seeds (rho k) := by
    intro k
    induction k with
    | zero => exact hi
    | succ k ih =>
        by_cases ho : owner (rho k) = player
        · exact outside_owned E owner player seeds _ ih ho _ (hf.1 k)
        · have hop : owner (rho k) = !player := by
            cases hp : player <;> cases hx : owner (rho k) <;> simp_all
          rw [hf.2 k hop]
          exact hstay _ ih
  exact ⟨hall k, outside_seed E owner player seeds _ (hall k)⟩

/-- The standard positional reachability question, independent of the queue. -/
def Forces (i : X) : Prop :=
  ∃ sigma : X → X, (∀ j, owner j = player → E j (sigma j)) ∧
    ∀ rho, rho 0 = i → Follows E owner player sigma rho → ∃ k, rho k ∈ seeds

def paired (sigma tau : X → X) (i : X) : Nat → X
  | 0 => i
  | k + 1 =>
      let j := paired sigma tau i k
      if owner j = player then sigma j else tau j

theorem paired_follows (sigma tau : X → X)
    (hs : ∀ i, owner i = player → E i (sigma i))
    (ht : ∀ i, owner i = !player → E i (tau i)) (i : X) :
    Follows E owner player sigma (paired owner player sigma tau i) ∧
      Follows E owner (!player) tau (paired owner player sigma tau i) := by
  have hv : ∀ k, E (paired owner player sigma tau i k)
      (paired owner player sigma tau i (k + 1)) := by
    intro k
    by_cases ho : owner (paired owner player sigma tau i k) = player
    · simpa only [paired, if_pos ho] using hs _ ho
    · have hop : owner (paired owner player sigma tau i k) = !player := by
        cases hp : player <;> cases hx : owner (paired owner player sigma tau i k) <;> simp_all
      simpa only [paired, if_neg ho] using ht _ hop
  refine ⟨⟨hv, ?_⟩, ⟨hv, ?_⟩⟩
  · intro k ho; simp only [paired, if_pos ho]
  · intro k ho
    have hn : owner (paired owner player sigma tau i k) ≠ player := by
      cases hp : player <;> cases hx : owner (paired owner player sigma tau i k) <;> simp_all
    simp only [paired, if_neg hn]

theorem region_iff_forces (vertices : List X) (hv : ∀ i, i ∈ vertices)
    (ht : ∀ i, ∃ j, E i j) (i : X) :
    Region E owner player seeds i ↔ Forces E owner player seeds i := by
  constructor
  · intro hi
    obtain ⟨sigma, hlegal, hreach⟩ := reachability_strategy E owner player seeds vertices hv ht
    refine ⟨sigma, fun j _ => hlegal j, ?_⟩
    intro rho hzero hf
    have hr : Region E owner player seeds (rho 0) := by simpa only [hzero] using hi
    obtain ⟨k, _, hk, _⟩ := hreach rho hf hr
    exact ⟨k, hk⟩
  · rintro ⟨sigma, hlegal, hreach⟩
    classical
    by_contra hi
    obtain ⟨tau, htau, havoid⟩ := avoidance_strategy E owner player seeds ht
    have hf := paired_follows E owner player sigma tau hlegal (fun j _ => htau j) i
    obtain ⟨k, hk⟩ := hreach (paired owner player sigma tau i) rfl hf.1
    exact (havoid _ hf.2 hi k).2 hk

end ATLWeakGames.AttractorStrategies
