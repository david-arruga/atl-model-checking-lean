import Lean.Elab.Tactic.Omega

/-!
PATH2 v0.02: candidate proof sources, NOT compiled in the delivery environment.
Elementary sequence lemmas used by the M1 recolouring proof. No assumptions
about the ATL compiler, an arena generator, or winning regions are introduced.
-/
namespace Path2

/-- Cofinal occurrences, not merely one successful visit. -/
def InfinitelyOften (P : Nat → Prop) : Prop :=
  ∀ n, ∃ m, n ≤ m ∧ P m

/-- The limiting-colour presentation, used only for bounded monotone colours. -/
def EventuallyEven (c : Nat → Nat) : Prop :=
  ∃ p n, p % 2 = 0 ∧ ∀ m, n ≤ m → c m = p

theorem le_of_successive {c : Nat → Nat}
    (hstep : ∀ n, c n ≤ c (n + 1)) {m n : Nat} (hmn : m ≤ n) :
    c m ≤ c n := by
  have aux : ∀ k, m ≤ k → c m ≤ c k := by
    intro k
    induction k with
    | zero =>
        intro hm
        have heq : m = 0 := by omega
        subst m
        exact Nat.le_refl _
    | succ k ih =>
        intro hm
        by_cases hmk : m ≤ k
        · exact Nat.le_trans (ih hmk) (hstep k)
        · have heq : m = k + 1 := by omega
          subst m
          exact Nat.le_refl _
  exact aux n hmn

theorem eventually_constant_of_bounded_monotone (K : Nat) (c : Nat → Nat)
    (hbound : ∀ n, c n ≤ K) (hstep : ∀ n, c n ≤ c (n + 1)) :
    ∃ p n, ∀ m, n ≤ m → c m = p := by
  induction K generalizing c with
  | zero =>
      refine ⟨0, 0, ?_⟩
      intro m _
      have hm := hbound m
      omega
  | succ K ih =>
      by_cases hmax : ∃ n, c n = K + 1
      · obtain ⟨n, hn⟩ := hmax
        refine ⟨K + 1, n, ?_⟩
        intro m hnm
        have hlo := le_of_successive hstep hnm
        have hhi := hbound m
        omega
      · have hsmall : ∀ n, c n ≤ K := by
          intro n
          have hn := hbound n
          have hne : c n ≠ K + 1 := by
            intro heq
            exact hmax ⟨n, heq⟩
          omega
        exact ih c hsmall hstep

theorem eventuallyEven_iff_infinitelyOften_even (K : Nat) (c : Nat → Nat)
    (hbound : ∀ n, c n ≤ K) (hstep : ∀ n, c n ≤ c (n + 1)) :
    EventuallyEven c ↔ InfinitelyOften (fun n => c n % 2 = 0) := by
  constructor
  · rintro ⟨p, start, hp, htail⟩ n
    refine ⟨n + start, by omega, ?_⟩
    change c (n + start) % 2 = 0
    rw [htail (n + start) (by omega)]
    exact hp
  · intro hio
    obtain ⟨p, start, htail⟩ :=
      eventually_constant_of_bounded_monotone K c hbound hstep
    obtain ⟨m, hm, heven⟩ := hio start
    have hp : p % 2 = 0 := by
      rw [htail m hm] at heven
      exact heven
    exact ⟨p, start, hp, htail⟩

/-- A past witness must be cofinal too. The initial auxiliary fragment is
excluded by choosing an occurrence at least `window` steps beyond the query. -/
theorem infinitelyOften_iff_of_bounded_past
    (original lifted : Nat → Prop) (window : Nat)
    (hforward : ∀ n, original n → lifted n)
    (hpast : ∀ m, window ≤ m → lifted m →
      ∃ k, k ≤ m ∧ m ≤ k + window ∧ original k) :
    InfinitelyOften original ↔ InfinitelyOften lifted := by
  constructor
  · intro h n
    obtain ⟨m, hm, hgood⟩ := h n
    exact ⟨m, hm, hforward m hgood⟩
  · intro h n
    obtain ⟨m, hm, hgood⟩ := h (n + window)
    obtain ⟨k, hkm, hmk, hobs⟩ := hpast m (by omega) hgood
    exact ⟨k, by omega, hobs⟩

end Path2
