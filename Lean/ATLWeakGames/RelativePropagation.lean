import ATLWeakGames.RelativeAttractor

/-!
# Propagation in the active subarena

Changing the phase player preserves the processed set. The residual counters account for
successors removed in preceding phases.
-/
namespace ATLWeakGames.RelativePropagation

open CounterPropagation PropagationMembership
open IndexedSolverData (degree Bounded)

def Covered {n : Nat} (old : Fin n → Prop) (s : State n) : Prop :=
  ∀ i, old i → i ∈ WorkQueue.done s.queue

def Settled {n : Nat} (out : IndexedAdjacency.Rows n) (owner : Fin n → Bool)
    (player : Bool) (old : Fin n → Prop) (s : State n) : Prop :=
  (∀ i j, owner i = player → edge out i j → ¬ old j → j ∈ WorkQueue.done s.queue →
    i ∈ s.queue.items.toList) ∧
  (∀ i, degree s.counts i = 0 → i ∈ s.queue.items.toList)

theorem stepTimed_covered {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (pred : IndexedAdjacency.Rows n) (hp : Bounded pred) (old : Fin n → Prop)
    (s : State n) (hs : Covered old s) : Covered old (stepTimed c owner player pred hp s).1.2 := by
  cases h : (WorkQueue.popTimed c.queue s.queue).1.1 with
  | none => simpa only [stepTimed_none c owner player pred hp s h] using hs
  | some j =>
      have ht := (stepTimed_tag c owner player pred hp s).trans h
      intro i hi
      rw [(stepTimed_progress c owner player pred hp s j ht).1]
      exact List.mem_append.mpr (Or.inl (hs i hi))

theorem runTimed_covered {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (pred : IndexedAdjacency.Rows n) (hp : Bounded pred) (old : Fin n → Prop)
    (fuel : Nat) (s : State n) (hs : Covered old s) :
    Covered old (runTimed c owner player pred hp fuel s).1 := by
  induction fuel generalizing s with
  | zero => exact hs
  | succ fuel ih =>
      have ht := stepTimed_covered c owner player pred hp old s hs
      cases h : (stepTimed c owner player pred hp s).1.1
      · simpa only [runTimed, h] using ht
      · simpa only [runTimed, h] using ih _ ht

theorem stepTimed_settled {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (out pred : IndexedAdjacency.Rows n) (hp : Bounded pred)
    (hm : ∀ i j : Fin n, (IndexedAdjacency.read pred j).count i.val =
      (IndexedAdjacency.read out i).count j.val) (old : Fin n → Prop)
    (s : State n) (hs : Settled out owner player old s) :
    Settled out owner player old (stepTimed c owner player pred hp s).1.2 := by
  cases h : (WorkQueue.popTimed c.queue s.queue).1.1 with
  | none => simpa only [stepTimed_none c owner player pred hp s h] using hs
  | some j =>
      have ht := (stepTimed_tag c owner player pred hp s).trans h
      have hd := (stepTimed_progress c owner player pred hp s j ht).1
      constructor
      · intro i k ho he ha hk
        rw [hd] at hk
        rcases List.mem_append.mp hk with hold | hnew
        · exact stepTimed_mono c owner player pred hp s i (hs.1 i k ho he ha hold)
        · have heq : k = j := by simpa using hnew
          subst k
          exact (stepTimed_mem_some c owner player pred hp s j h i).mpr
            (Or.inr ⟨(transpose_edge out pred hm i j).mpr he, Or.inl ho⟩)
      · intro i hz
        by_cases hi : i ∈ s.queue.items.toList
        · exact stepTimed_mono c owner player pred hp s i hi
        · have hpos : 0 < degree s.counts i := by
            have hn : degree s.counts i ≠ 0 := fun he => hi (hs.2 i he)
            omega
          have he := stepTimed_degree_some c owner player pred hp s j h i
          have hle : degree s.counts i ≤ (IndexedAdjacency.read pred j).count i.val := by omega
          have hmem : i.val ∈ IndexedAdjacency.read pred j := List.count_pos_iff.mp (by omega)
          exact (stepTimed_mem_some c owner player pred hp s j h i).mpr (Or.inr ⟨hmem, Or.inr hle⟩)

theorem runTimed_settled {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (out pred : IndexedAdjacency.Rows n) (hp : Bounded pred)
    (hm : ∀ i j : Fin n, (IndexedAdjacency.read pred j).count i.val =
      (IndexedAdjacency.read out i).count j.val) (old : Fin n → Prop)
    (fuel : Nat) (s : State n) (hs : Settled out owner player old s) :
    Settled out owner player old (runTimed c owner player pred hp fuel s).1 := by
  induction fuel generalizing s with
  | zero => exact hs
  | succ fuel ih =>
      have ht := stepTimed_settled c owner player out pred hp hm old s hs
      cases h : (stepTimed c owner player pred hp s).1.1
      · simpa only [runTimed, h] using ht
      · simpa only [runTimed, h] using ih _ ht

theorem exhausted_closed {n : Nat} (out : IndexedAdjacency.Rows n) (hb : Bounded out)
    (owner : Fin n → Bool) (player : Bool) (old : Fin n → Prop) (s : State n)
    (hi : Invariant out s) (hc : Covered old s) (hs : Settled out owner player old s)
    (he : s.queue.cursor = s.queue.items.size) :
    RelativeAttractor.Closed (edge out) owner player (fun i => ¬ old i)
      (fun i => ¬ old i ∧ i ∈ s.queue.items.toList) := by
  classical
  intro i h
  refine ⟨h.1, ?_⟩
  rcases h.2 with ⟨ho, j, hj, ha, hq⟩ | ⟨_, hall⟩
  · apply hs.1 i j ho hj ha
    rw [done_eq_items s.queue he]
    exact hq.2
  · apply hs.2 i
    apply invariant_zero_of_fin out hb s hi i
    intro j hj
    by_cases ha : old j
    · exact hc j ha
    · rw [done_eq_items s.queue he]
      exact (hall j hj ha).2

theorem stepTimed_sound {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (out pred : IndexedAdjacency.Rows n) (hp : Bounded pred)
    (hm : ∀ i j : Fin n, (IndexedAdjacency.read pred j).count i.val =
      (IndexedAdjacency.read out i).count j.val) (old : Fin n → Prop)
    (s : State n) (hi : Invariant out s) (hcov : Covered old s)
    (S : Fin n → Prop) (hc : RelativeAttractor.Closed (edge out) owner player (fun i => ¬ old i) S)
    (hq : ∀ i, ¬ old i → i ∈ s.queue.items.toList → S i) :
    ∀ i, ¬ old i → i ∈ (stepTimed c owner player pred hp s).1.2.queue.items.toList → S i := by
  cases h : (WorkQueue.popTimed c.queue s.queue).1.1 with
  | none => simpa only [stepTimed_none c owner player pred hp s h] using hq
  | some j =>
      let t := (stepTimed c owner player pred hp s).1.2
      have ht := (stepTimed_tag c owner player pred hp s).trans h
      have hg := stepTimed_progress c owner player pred hp s j ht
      have hja : ¬ old j := fun hj => hg.2.1 (hcov j hj)
      have hjS : S j := hq j hja (popTimed_mem c.queue s.queue j h)
      have hdone : ∀ k, ¬ old k → k ∈ WorkQueue.done t.queue → S k := by
        intro k ha hk
        rw [hg.1] at hk
        rcases List.mem_append.mp hk with hold | hnew
        · exact hq k ha (done_mem s.queue k hold)
        · have heq : k = j := by simpa using hnew
          simpa only [heq] using hjS
      have hit : Invariant out t := stepTimed_invariant c owner player out pred hp hm s hi
      intro i ha hmem
      rcases (stepTimed_mem_some c owner player pred hp s j h i).mp hmem with hold | ⟨hpj, htrigger⟩
      · exact hq i ha hold
      · apply hc i
        refine ⟨ha, ?_⟩
        by_cases ho : owner i = player
        · exact Or.inl ⟨ho, j, (transpose_edge out pred hm i j).mp hpj, hja, hjS⟩
        · have hle := htrigger.resolve_left ho
          have hdg := stepTimed_degree_some c owner player pred hp s j h i
          have hz : degree t.counts i = 0 := by
            change degree t.counts i = _ at hdg
            omega
          exact Or.inr ⟨ho, fun k hk hka => hdone k hka (invariant_zero_fin out t hit i hz k hk)⟩

theorem runTimed_sound {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (out pred : IndexedAdjacency.Rows n) (hp : Bounded pred)
    (hm : ∀ i j : Fin n, (IndexedAdjacency.read pred j).count i.val =
      (IndexedAdjacency.read out i).count j.val) (old : Fin n → Prop)
    (fuel : Nat) (s : State n) (hi : Invariant out s) (hcov : Covered old s)
    (S : Fin n → Prop) (hc : RelativeAttractor.Closed (edge out) owner player (fun i => ¬ old i) S)
    (hq : ∀ i, ¬ old i → i ∈ s.queue.items.toList → S i) :
    ∀ i, ¬ old i → i ∈ (runTimed c owner player pred hp fuel s).1.queue.items.toList → S i := by
  induction fuel generalizing s with
  | zero => exact hq
  | succ fuel ih =>
      have hit := stepTimed_invariant c owner player out pred hp hm s hi
      have hct := stepTimed_covered c owner player pred hp old s hcov
      have hqt := stepTimed_sound c owner player out pred hp hm old s hi hcov S hc hq
      cases h : (stepTimed c owner player pred hp s).1.1
      · simpa only [runTimed, h] using hqt
      · simpa only [runTimed, h] using ih _ hit hct hqt

theorem runTimed_region_iff {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (out pred : IndexedAdjacency.Rows n) (hb : Bounded out) (hp : Bounded pred)
    (hm : ∀ i j : Fin n, (IndexedAdjacency.read pred j).count i.val =
      (IndexedAdjacency.read out i).count j.val) (old : Fin n → Prop)
    (fuel : Nat) (s : State n) (hi : Invariant out s) (hcov : Covered old s)
    (hs : Settled out owner player old s) (seeds : List (Fin n))
    (hin : ∀ i ∈ seeds, ¬ old i → i ∈ s.queue.items.toList)
    (hsound : ∀ i, ¬ old i → i ∈ s.queue.items.toList →
      RelativeAttractor.Region (edge out) owner player (fun j => ¬ old j) seeds i)
    (hf : n ≤ s.queue.cursor + fuel) (i : Fin n) :
    (¬ old i ∧ i ∈ (runTimed c owner player pred hp fuel s).1.queue.items.toList) ↔
      RelativeAttractor.Region (edge out) owner player (fun j => ¬ old j) seeds i := by
  let t := (runTimed c owner player pred hp fuel s).1
  have hit : Invariant out t := runTimed_invariant c owner player out pred hp hm fuel s hi
  have hct : Covered old t := runTimed_covered c owner player pred hp old fuel s hcov
  have hst : Settled out owner player old t := runTimed_settled c owner player
    out pred hp hm old fuel s hs
  have het : t.queue.cursor = t.queue.items.size :=
    runTimed_exhausted c owner player pred hp fuel s hf
  constructor
  · rintro ⟨ha, hq⟩
    exact runTimed_sound c owner player out pred hp hm old fuel s hi hcov _
      (RelativeAttractor.region_closed (edge out) owner player (fun j => ¬ old
        j) seeds) hsound i ha hq
  · intro h
    exact h (fun j => ¬ old j ∧ j ∈ t.queue.items.toList)
      (fun j hj ha => ⟨ha, runTimed_mono c owner player pred hp fuel s j (hin j hj ha)⟩)
      (exhausted_closed out hb owner player old t hit hct hst het)

end ATLWeakGames.RelativePropagation
