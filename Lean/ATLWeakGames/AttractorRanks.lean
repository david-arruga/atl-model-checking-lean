import ATLWeakGames.AttractorClosure

/-!
# Ranks in a finite attractor

The first layer containing a vertex defines its reachability rank. These layers are used in
the proof and need not be stored by the solver.
-/
namespace ATLWeakGames.AttractorRanks

open AttractorClosure

variable {X : Type} (E : X → X → Prop) (owner : X → Bool) (player : Bool)
variable (seeds : List X)

def Layer : Nat → X → Prop
  | 0, i => i ∈ seeds
  | k + 1, i => i ∈ seeds ∨ Pre E owner player (Layer k) i

theorem layer_seed (k : Nat) (i : X) (hi : i ∈ seeds) :
    Layer E owner player seeds k i := by
  cases k with
  | zero => exact hi
  | succ k => exact Or.inl hi

theorem layer_step (k : Nat) (i : X) :
    Layer E owner player seeds k i → Layer E owner player seeds (k + 1) i := by
  induction k generalizing i with
  | zero => exact Or.inl
  | succ k ih =>
      rintro (hs | hp)
      · exact Or.inl hs
      · exact Or.inr (pre_mono E owner player _ _ ih i hp)

theorem layer_mono {k l : Nat} (h : k ≤ l) (i : X)
    (hi : Layer E owner player seeds k i) : Layer E owner player seeds l i := by
  induction l with
  | zero =>
      have hk : k = 0 := by omega
      simpa only [hk] using hi
  | succ l ih =>
      by_cases he : k = l + 1
      · simpa only [he] using hi
      · exact layer_step E owner player seeds l i (ih (by omega))

theorem layer_region (k : Nat) (i : X) (hi : Layer E owner player seeds k i) :
    Region E owner player seeds i := by
  induction k generalizing i with
  | zero => exact region_seed E owner player seeds i hi
  | succ k ih =>
      rcases hi with hs | hp
      · exact region_seed E owner player seeds i hs
      · exact region_closed E owner player seeds i (pre_mono E owner player _ _ ih i hp)

/-- A finite list of vertices with finite ranks has a common upper layer. -/
theorem list_layer_bound (xs : List X) (P : X → Prop)
    (h : ∀ i ∈ xs, P i → ∃ k, Layer E owner player seeds k i) :
    ∃ k, ∀ i ∈ xs, P i → Layer E owner player seeds k i := by
  classical
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
      obtain ⟨k, hk⟩ := ih (fun i hi => h i (List.mem_cons_of_mem x hi))
      by_cases hx : P x
      · obtain ⟨l, hl⟩ := h x (by simp) hx
        refine ⟨k + l, ?_⟩
        intro i hi hp
        rcases List.mem_cons.mp hi with he | ht
        · subst i
          exact layer_mono E owner player seeds (by omega) x hl
        · exact layer_mono E owner player seeds (by omega) i (hk i ht hp)
      · refine ⟨k, ?_⟩
        intro i hi hp
        rcases List.mem_cons.mp hi with he | ht
        · subst i; exact (hx hp).elim
        · exact hk i ht hp

theorem region_iff_layer (vertices : List X) (hv : ∀ i, i ∈ vertices) (i : X) :
    Region E owner player seeds i ↔ ∃ k, Layer E owner player seeds k i := by
  constructor
  · intro hi
    apply hi (fun j => ∃ k, Layer E owner player seeds k j)
    · intro j hj; exact ⟨0, hj⟩
    · intro j hj
      rcases hj with ⟨ho, t, he, k, hk⟩ | ⟨ho, hall⟩
      · exact ⟨k + 1, Or.inr (Or.inl ⟨ho, t, he, hk⟩)⟩
      · obtain ⟨k, hk⟩ := list_layer_bound E owner player seeds vertices (E j)
          (fun t _ ht => hall t ht)
        exact ⟨k + 1, Or.inr (Or.inr ⟨ho, fun t ht => hk t (hv t) ht⟩)⟩
  · rintro ⟨k, hk⟩; exact layer_region E owner player seeds k i hk

noncomputable def rank (i : X) : Nat := by
  classical
  exact if h : ∃ k, Layer E owner player seeds k i then Nat.find h else 0

theorem rank_layer (i : X) (h : ∃ k, Layer E owner player seeds k i) :
    Layer E owner player seeds (rank E owner player seeds i) i := by
  classical
  simpa only [rank, dif_pos h] using Nat.find_spec h

theorem rank_le (i : X) (k : Nat) (h : Layer E owner player seeds k i) :
    rank E owner player seeds i ≤ k := by
  classical
  have hex : ∃ l, Layer E owner player seeds l i := ⟨k, h⟩
  simpa only [rank, dif_pos hex] using Nat.find_min' hex h

theorem rank_descent (vertices : List X) (hv : ∀ i, i ∈ vertices)
    (i : X) (hi : Region E owner player seeds i) (hn : i ∉ seeds) :
    Pre E owner player
      (fun j => Region E owner player seeds j ∧
        rank E owner player seeds j < rank E owner player seeds i) i := by
  have hl := rank_layer E owner player seeds i
    ((region_iff_layer E owner player seeds vertices hv i).mp hi)
  cases hr : rank E owner player seeds i with
  | zero => rw [hr] at hl; exact (hn hl).elim
  | succ k =>
      rw [hr] at hl
      have hp : Pre E owner player (Layer E owner player seeds k) i := hl.resolve_left hn
      apply pre_mono E owner player _ _ _ i hp
      intro j hj
      refine ⟨layer_region E owner player seeds k j hj, ?_⟩
      have hle := rank_le E owner player seeds j k hj
      omega

end ATLWeakGames.AttractorRanks
