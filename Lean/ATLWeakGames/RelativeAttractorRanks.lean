import ATLWeakGames.RelativeAttractor

/-!
# Ranks in the active region

The first attractor layer containing a vertex defines its relative rank. Inactive vertices
are excluded from every layer, including the seed layer.
-/
namespace ATLWeakGames.RelativeAttractorRanks

open RelativeAttractor

variable {X : Type} (E : X → X → Prop) (owner : X → Bool) (player : Bool)
variable (active : X → Prop) (seeds : List X)

def Layer : Nat → X → Prop
  | 0, i => i ∈ seeds ∧ active i
  | k + 1, i => (i ∈ seeds ∧ active i) ∨ Pre E owner player active (Layer k) i

theorem layer_seed (k : Nat) (i : X) (hi : i ∈ seeds) (ha : active i) :
    Layer E owner player active seeds k i := by
  cases k with
  | zero => exact ⟨hi, ha⟩
  | succ k => exact Or.inl ⟨hi, ha⟩

theorem layer_step (k : Nat) (i : X) :
    Layer E owner player active seeds k i → Layer E owner player active seeds (k + 1) i := by
  induction k generalizing i with
  | zero => exact Or.inl
  | succ k ih =>
      rintro (hs | hp)
      · exact Or.inl hs
      · exact Or.inr (pre_mono E owner player active _ _ ih i hp)

theorem layer_mono {k l : Nat} (h : k ≤ l) (i : X)
    (hi : Layer E owner player active seeds k i) : Layer E owner player active seeds l i := by
  induction l with
  | zero =>
      have hk : k = 0 := by omega
      simpa only [hk] using hi
  | succ l ih =>
      by_cases he : k = l + 1
      · simpa only [he] using hi
      · exact layer_step E owner player active seeds l i (ih (by omega))

theorem layer_region (k : Nat) (i : X) (hi : Layer E owner player active seeds k i) :
    Region E owner player active seeds i := by
  induction k generalizing i with
  | zero => exact region_seed E owner player active seeds i hi.1 hi.2
  | succ k ih =>
      rcases hi with hs | hp
      · exact region_seed E owner player active seeds i hs.1 hs.2
      · exact region_closed E owner player active seeds i (pre_mono E owner
          player active _ _ ih i hp)

theorem list_layer_bound (xs : List X) (P : X → Prop)
    (h : ∀ i ∈ xs, P i → ∃ k, Layer E owner player active seeds k i) :
    ∃ k, ∀ i ∈ xs, P i → Layer E owner player active seeds k i := by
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
          exact layer_mono E owner player active seeds (by omega) x hl
        · exact layer_mono E owner player active seeds (by omega) i (hk i ht hp)
      · refine ⟨k, ?_⟩
        intro i hi hp
        rcases List.mem_cons.mp hi with he | ht
        · subst i; exact (hx hp).elim
        · exact hk i ht hp

theorem region_iff_layer (vertices : List X) (hv : ∀ i, i ∈ vertices) (i : X) :
    Region E owner player active seeds i ↔ ∃ k, Layer E owner player active seeds k i := by
  constructor
  · intro hi
    apply hi (fun j => ∃ k, Layer E owner player active seeds k j)
    · intro j hj ha; exact ⟨0, hj, ha⟩
    · intro j hj
      rcases hj.2 with ⟨ho, t, he, ha, k, hk⟩ | ⟨ho, hall⟩
      · exact ⟨k + 1, Or.inr ⟨hj.1, Or.inl ⟨ho, t, he, ha, hk⟩⟩⟩
      · obtain ⟨k, hk⟩ := list_layer_bound E owner player active seeds vertices
          (fun t => E j t ∧ active t) (fun t _ ht => hall t ht.1 ht.2)
        exact ⟨k + 1, Or.inr ⟨hj.1, Or.inr ⟨ho, fun t he ha => hk t (hv t) ⟨he, ha⟩⟩⟩⟩
  · rintro ⟨k, hk⟩; exact layer_region E owner player active seeds k i hk

noncomputable def rank (i : X) : Nat := by
  classical
  exact if h : ∃ k, Layer E owner player active seeds k i then Nat.find h else 0

theorem rank_layer (i : X) (h : ∃ k, Layer E owner player active seeds k i) :
    Layer E owner player active seeds (rank E owner player active seeds i) i := by
  classical
  simpa only [rank, dif_pos h] using Nat.find_spec h

theorem rank_le (i : X) (k : Nat) (h : Layer E owner player active seeds k i) :
    rank E owner player active seeds i ≤ k := by
  classical
  have hex : ∃ l, Layer E owner player active seeds l i := ⟨k, h⟩
  simpa only [rank, dif_pos hex] using Nat.find_min' hex h

theorem rank_descent (vertices : List X) (hv : ∀ i, i ∈ vertices)
    (i : X) (hi : Region E owner player active seeds i) (hn : i ∉ seeds) :
    Pre E owner player active
      (fun j => Region E owner player active seeds j ∧
        rank E owner player active seeds j < rank E owner player active seeds i) i := by
  have hl := rank_layer E owner player active seeds i
    ((region_iff_layer E owner player active seeds vertices hv i).mp hi)
  cases hr : rank E owner player active seeds i with
  | zero => rw [hr] at hl; exact (hn hl.1).elim
  | succ k =>
      rw [hr] at hl
      have hp : Pre E owner player active (Layer E owner player active seeds k) i :=
        hl.resolve_left (fun hs => hn hs.1)
      apply pre_mono E owner player active _ _ _ i hp
      intro j hj
      refine ⟨layer_region E owner player active seeds k j hj, ?_⟩
      have hle := rank_le E owner player active seeds j k hj
      omega

end ATLWeakGames.RelativeAttractorRanks
