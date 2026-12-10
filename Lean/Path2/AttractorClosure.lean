import Path2.PropagationMembership

/-! A proof-only least controllable-predecessor fixed point, and its exact
characterization by the existing queue loop once that loop is exhausted.
No fixed-point specification is executed by the solver. -/
namespace Path2.AttractorClosure

open CounterPropagation PropagationMembership
open IndexedSolverData (degree Bounded)

def Pre {X : Type} (E : X → X → Prop) (owner : X → Bool) (player : Bool)
    (S : X → Prop) (i : X) : Prop :=
  (owner i = player ∧ ∃ j, E i j ∧ S j) ∨
    (owner i ≠ player ∧ ∀ j, E i j → S j)

def Closed {X : Type} (E : X → X → Prop) (owner : X → Bool) (player : Bool)
    (S : X → Prop) : Prop := ∀ i, Pre E owner player S i → S i

def Region {X : Type} (E : X → X → Prop) (owner : X → Bool) (player : Bool)
    (seeds : List X) (i : X) : Prop :=
  ∀ S : X → Prop, (∀ j ∈ seeds, S j) → Closed E owner player S → S i

theorem pre_mono {X : Type} (E : X → X → Prop) (owner : X → Bool) (player : Bool)
    (S T : X → Prop) (h : ∀ i, S i → T i) (i : X) :
    Pre E owner player S i → Pre E owner player T i := by
  rintro (⟨ho, j, he, hs⟩ | ⟨ho, hall⟩)
  · exact Or.inl ⟨ho, j, he, h j hs⟩
  · exact Or.inr ⟨ho, fun j he => h j (hall j he)⟩

theorem region_seed {X : Type} (E : X → X → Prop) (owner : X → Bool) (player : Bool)
    (seeds : List X) (i : X) (hi : i ∈ seeds) : Region E owner player seeds i := by
  intro S hs _
  exact hs i hi

theorem region_least {X : Type} (E : X → X → Prop) (owner : X → Bool) (player : Bool)
    (seeds : List X) (S : X → Prop) (hs : ∀ i ∈ seeds, S i)
    (hc : Closed E owner player S) (i : X) (hi : Region E owner player seeds i) : S i :=
  hi S hs hc

theorem region_closed {X : Type} (E : X → X → Prop) (owner : X → Bool) (player : Bool)
    (seeds : List X) : Closed E owner player (Region E owner player seeds) := by
  intro i hi S hs hc
  exact hc i (pre_mono E owner player _ S (fun j hj => hj S hs hc) i hi)

theorem region_unfold {X : Type} (E : X → X → Prop) (owner : X → Bool) (player : Bool)
    (seeds : List X) (i : X) :
    Region E owner player seeds i ↔ i ∈ seeds ∨ Pre E owner player (Region E owner player seeds) i := by
  constructor
  · intro hi
    let S : X → Prop := fun j => j ∈ seeds ∨ Pre E owner player (Region E owner player seeds) j
    have hsub : ∀ j, S j → Region E owner player seeds j := by
      intro j hj
      rcases hj with hs | hp
      · exact region_seed E owner player seeds j hs
      · exact region_closed E owner player seeds j hp
    exact hi S (fun j hj => Or.inl hj)
      (fun j hj => Or.inr (pre_mono E owner player S _ hsub j hj))
  · rintro (hs | hp)
    · exact region_seed E owner player seeds i hs
    · exact region_closed E owner player seeds i hp

/-- All effects of already processed vertices have been reflected in marks.
The zero clause covers either owner; initial totality makes it initially vacuous. -/
def Settled {n : Nat} (out : IndexedAdjacency.Rows n) (owner : Fin n → Bool)
    (player : Bool) (s : State n) : Prop :=
  (∀ i j, owner i = player → edge out i j → j ∈ WorkQueue.done s.queue →
    i ∈ s.queue.items.toList) ∧
  (∀ i, degree s.counts i = 0 → i ∈ s.queue.items.toList)

theorem stepTimed_settled {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (out pred : IndexedAdjacency.Rows n) (hp : Bounded pred)
    (hm : ∀ i j : Fin n, (IndexedAdjacency.read pred j).count i.val =
      (IndexedAdjacency.read out i).count j.val) (s : State n) (hs : Settled out owner player s) :
    Settled out owner player (stepTimed c owner player pred hp s).1.2 := by
  cases h : (WorkQueue.popTimed c.queue s.queue).1.1 with
  | none => simpa only [stepTimed_none c owner player pred hp s h] using hs
  | some j =>
      have ht : (stepTimed c owner player pred hp s).1.1 = some j :=
        (stepTimed_tag c owner player pred hp s).trans h
      have hd := (stepTimed_progress c owner player pred hp s j ht).1
      constructor
      · intro i k ho he hk
        rw [hd] at hk
        rcases List.mem_append.mp hk with hold | hnew
        · exact stepTimed_mono c owner player pred hp s i (hs.1 i k ho he hold)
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
      (IndexedAdjacency.read out i).count j.val) (fuel : Nat) (s : State n)
    (hs : Settled out owner player s) :
    Settled out owner player (runTimed c owner player pred hp fuel s).1 := by
  induction fuel generalizing s with
  | zero => exact hs
  | succ fuel ih =>
      have ht := stepTimed_settled c owner player out pred hp hm s hs
      cases h : (stepTimed c owner player pred hp s).1.1
      · simpa only [runTimed, h] using ht
      · simpa only [runTimed, h] using ih _ ht

theorem exhausted_closed {n : Nat} (out : IndexedAdjacency.Rows n) (hb : Bounded out)
    (owner : Fin n → Bool) (player : Bool) (s : State n) (hi : Invariant out s)
    (hs : Settled out owner player s) (he : s.queue.cursor = s.queue.items.size) :
    Closed (edge out) owner player (fun i => i ∈ s.queue.items.toList) := by
  intro i h
  rcases h with ⟨ho, j, hj, hq⟩ | ⟨_, hall⟩
  · apply hs.1 i j ho hj
    rw [done_eq_items s.queue he]
    exact hq
  · apply hs.2 i
    apply invariant_zero_of_fin out hb s hi i
    intro j hj
    rw [done_eq_items s.queue he]
    exact hall j hj

theorem stepTimed_sound {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (out pred : IndexedAdjacency.Rows n) (hp : Bounded pred)
    (hm : ∀ i j : Fin n, (IndexedAdjacency.read pred j).count i.val =
      (IndexedAdjacency.read out i).count j.val) (s : State n) (hi : Invariant out s)
    (S : Fin n → Prop) (hc : Closed (edge out) owner player S)
    (hq : ∀ i ∈ s.queue.items.toList, S i) :
    ∀ i ∈ (stepTimed c owner player pred hp s).1.2.queue.items.toList, S i := by
  cases h : (WorkQueue.popTimed c.queue s.queue).1.1 with
  | none => simpa only [stepTimed_none c owner player pred hp s h] using hq
  | some j =>
      let t := (stepTimed c owner player pred hp s).1.2
      have ht : (stepTimed c owner player pred hp s).1.1 = some j :=
        (stepTimed_tag c owner player pred hp s).trans h
      have hd : WorkQueue.done t.queue = WorkQueue.done s.queue ++ [j] :=
        (stepTimed_progress c owner player pred hp s j ht).1
      have hjS : S j := hq j (popTimed_mem c.queue s.queue j h)
      have hdone : ∀ k ∈ WorkQueue.done t.queue, S k := by
        intro k hk
        rw [hd] at hk
        rcases List.mem_append.mp hk with hold | hnew
        · exact hq k (done_mem s.queue k hold)
        · have heq : k = j := by simpa using hnew
          simpa only [heq] using hjS
      have hit : Invariant out t := stepTimed_invariant c owner player out pred hp hm s hi
      intro i hmem
      rcases (stepTimed_mem_some c owner player pred hp s j h i).mp hmem with hold | ⟨hpj, htrigger⟩
      · exact hq i hold
      · by_cases ho : owner i = player
        · exact hc i (Or.inl ⟨ho, j, (transpose_edge out pred hm i j).mp hpj, hjS⟩)
        · have hle := htrigger.resolve_left ho
          have hdg := stepTimed_degree_some c owner player pred hp s j h i
          have hz : degree t.counts i = 0 := by
            change degree t.counts i = _ at hdg
            omega
          exact hc i (Or.inr ⟨ho, fun k hk => hdone k (invariant_zero_fin out t hit i hz k hk)⟩)

theorem runTimed_sound {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (out pred : IndexedAdjacency.Rows n) (hp : Bounded pred)
    (hm : ∀ i j : Fin n, (IndexedAdjacency.read pred j).count i.val =
      (IndexedAdjacency.read out i).count j.val) (fuel : Nat) (s : State n)
    (hi : Invariant out s) (S : Fin n → Prop) (hc : Closed (edge out) owner player S)
    (hq : ∀ i ∈ s.queue.items.toList, S i) :
    ∀ i ∈ (runTimed c owner player pred hp fuel s).1.queue.items.toList, S i := by
  induction fuel generalizing s with
  | zero => exact hq
  | succ fuel ih =>
      have hit := stepTimed_invariant c owner player out pred hp hm s hi
      have hqt := stepTimed_sound c owner player out pred hp hm s hi S hc hq
      cases h : (stepTimed c owner player pred hp s).1.1
      · simpa only [runTimed, h] using hqt
      · simpa only [runTimed, h] using ih _ hit hqt

theorem runTimed_region_iff {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (out pred : IndexedAdjacency.Rows n) (hb : Bounded out) (hp : Bounded pred)
    (hm : ∀ i j : Fin n, (IndexedAdjacency.read pred j).count i.val =
      (IndexedAdjacency.read out i).count j.val) (fuel : Nat) (s : State n)
    (hi : Invariant out s) (hs : Settled out owner player s) (seeds : List (Fin n))
    (hin : ∀ i ∈ seeds, i ∈ s.queue.items.toList)
    (hsound : ∀ i ∈ s.queue.items.toList, Region (edge out) owner player seeds i)
    (hf : n ≤ s.queue.cursor + fuel) (i : Fin n) :
    i ∈ (runTimed c owner player pred hp fuel s).1.queue.items.toList ↔
      Region (edge out) owner player seeds i := by
  let t := (runTimed c owner player pred hp fuel s).1
  have hit : Invariant out t := runTimed_invariant c owner player out pred hp hm fuel s hi
  have hst : Settled out owner player t := runTimed_settled c owner player out pred hp hm fuel s hs
  have het : t.queue.cursor = t.queue.items.size := runTimed_exhausted c owner player pred hp fuel s hf
  constructor
  · exact runTimed_sound c owner player out pred hp hm fuel s hi _
      (region_closed (edge out) owner player seeds) hsound i
  · intro h
    exact h (fun j => j ∈ t.queue.items.toList)
      (fun j hj => runTimed_mono c owner player pred hp fuel s j (hin j hj))
      (exhausted_closed out hb owner player t hit hst het)

end Path2.AttractorClosure
