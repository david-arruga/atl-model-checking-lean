import Path2.AttractorClosure

/-! Least attractors inside a specified active vertex set. Seeds outside that
set are ignored by the specification. All definitions here are proof-only. -/
namespace Path2.RelativeAttractor

variable {X : Type} (E : X → X → Prop) (owner : X → Bool) (player : Bool)
variable (active : X → Prop) (seeds : List X)

def Pre (S : X → Prop) (i : X) : Prop := active i ∧
  ((owner i = player ∧ ∃ j, E i j ∧ active j ∧ S j) ∨
    (owner i ≠ player ∧ ∀ j, E i j → active j → S j))

def Closed (S : X → Prop) : Prop := ∀ i, Pre E owner player active S i → S i

def Region (i : X) : Prop :=
  ∀ S : X → Prop, (∀ j ∈ seeds, active j → S j) → Closed E owner player active S → S i

theorem pre_mono (S T : X → Prop) (h : ∀ i, S i → T i) (i : X)
    (hi : Pre E owner player active S i) : Pre E owner player active T i := by
  refine ⟨hi.1, ?_⟩
  rcases hi.2 with ⟨ho, j, he, ha, hs⟩ | ⟨ho, hall⟩
  · exact Or.inl ⟨ho, j, he, ha, h j hs⟩
  · exact Or.inr ⟨ho, fun j he ha => h j (hall j he ha)⟩

theorem region_active (i : X) (hi : Region E owner player active seeds i) : active i :=
  hi active (fun _ _ ha => ha) (fun _ hp => hp.1)

theorem region_seed (i : X) (hi : i ∈ seeds) (ha : active i) :
    Region E owner player active seeds i := fun _ hs _ => hs i hi ha

theorem region_closed : Closed E owner player active (Region E owner player active seeds) := by
  intro i hi S hs hc
  exact hc i (pre_mono E owner player active _ S (fun j hj => hj S hs hc) i hi)

theorem region_unfold (i : X) : Region E owner player active seeds i ↔
    (i ∈ seeds ∧ active i) ∨ Pre E owner player active (Region E owner player active seeds) i := by
  constructor
  · intro hi
    let S : X → Prop := fun j => (j ∈ seeds ∧ active j) ∨
      Pre E owner player active (Region E owner player active seeds) j
    have hsub : ∀ j, S j → Region E owner player active seeds j := by
      intro j hj
      rcases hj with ⟨hs, ha⟩ | hp
      · exact region_seed E owner player active seeds j hs ha
      · exact region_closed E owner player active seeds j hp
    exact hi S (fun j hs ha => Or.inl ⟨hs, ha⟩)
      (fun j hp => Or.inr (pre_mono E owner player active S _ hsub j hp))
  · rintro (⟨hs, ha⟩ | hp)
    · exact region_seed E owner player active seeds i hs ha
    · exact region_closed E owner player active seeds i hp

/-- The guarded specification is the ordinary attractor in the induced graph.
The list correspondence is only a proof interface, never a solver input. -/
theorem region_induced_iff (qs : List {i : X // active i})
    (hq : ∀ i : {i : X // active i}, i.val ∈ seeds ↔ i ∈ qs)
    (i : {i : X // active i}) :
    Region E owner player active seeds i.val ↔
      AttractorClosure.Region (fun j k : {i : X // active i} => E j.val k.val)
        (fun j => owner j.val) player qs i := by
  constructor
  · intro hi T hs hc
    let S : X → Prop := fun j => ∀ h : active j, T ⟨j, h⟩
    have hseed : ∀ j ∈ seeds, active j → S j := by
      intro j hj _ ha
      exact hs ⟨j, ha⟩ ((hq ⟨j, ha⟩).mp hj)
    have hclosed : Closed E owner player active S := by
      intro j hj ha
      apply hc ⟨j, ha⟩
      rcases hj.2 with ⟨ho, k, he, hk, hS⟩ | ⟨ho, hall⟩
      · exact Or.inl ⟨ho, ⟨k, hk⟩, he, hS hk⟩
      · exact Or.inr ⟨ho, fun k he => hall k.val he k.property k.property⟩
    exact hi S hseed hclosed i.property
  · intro hi S hs hc
    apply hi (fun j => S j.val)
    · intro j hj; exact hs j.val ((hq j).mpr hj) j.property
    · intro j hj
      apply hc j.val
      refine ⟨j.property, ?_⟩
      rcases hj with ⟨ho, k, he, hk⟩ | ⟨ho, hall⟩
      · exact Or.inl ⟨ho, k.val, he, k.property, hk⟩
      · exact Or.inr ⟨ho, fun k he ha => hall ⟨k, ha⟩ he⟩

theorem outside_total (ht : ∀ i, active i → ∃ j, E i j ∧ active j)
    (i : X) (ha : active i) (hi : ¬ Region E owner player active seeds i) :
    ∃ j, E i j ∧ active j ∧ ¬ Region E owner player active seeds j := by
  classical
  by_cases ho : owner i = player
  · obtain ⟨j, he, hj⟩ := ht i ha
    exact ⟨j, he, hj, fun hr => hi (region_closed E owner player active seeds i
      ⟨ha, Or.inl ⟨ho, j, he, hj, hr⟩⟩)⟩
  · by_contra h
    apply hi (region_closed E owner player active seeds i ⟨ha, Or.inr ⟨ho, ?_⟩⟩)
    intro j he hj
    by_contra hr
    exact h ⟨j, he, hj, hr⟩

end Path2.RelativeAttractor
