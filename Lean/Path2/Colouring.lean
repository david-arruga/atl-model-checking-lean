import Path2.Sequences

/-! Candidate M1 arithmetic/sequence layer. All premises below remain visible.
This module alone does NOT establish that the origin-tagged CGS arena meets
those premises. In particular, bounded-past witnesses are not an axiom. -/
namespace Path2

inductive OriginTag (Q : Type)
  | live : Q → OriginTag Q
  | win
  | lose

def rejectionBit (accepting : Bool) : Nat := if accepting then 0 else 1

def liftedMark {Q : Type} (flag : Q → Bool) : OriginTag Q → Prop
  | .live q => flag q = true
  | .win => True
  | .lose => False

def priority {Q : Type} (rank : Q → Nat) (flag : Q → Bool)
    (cap : Nat) : OriginTag Q → Nat
  | .live q => 2 * (cap - rank q) + rejectionBit (flag q)
  | .win => 2 * cap + 2
  | .lose => 2 * cap + 3

/-- Equality of ranks alone is insufficient: the mark must agree as well.
This formulation allows different indices carrying the same formula label. -/
def RankedStep {Q : Type} (rank : Q → Nat) (flag : Q → Bool) :
    OriginTag Q → OriginTag Q → Prop
  | .live q, .live r => rank r < rank q ∨
      (rank r = rank q ∧ flag r = flag q)
  | .live _, .win | .live _, .lose => True
  | .win, .win | .lose, .lose => True
  | _, _ => False

theorem rejectionBit_le_one (b : Bool) : rejectionBit b ≤ 1 := by
  cases b <;> decide

theorem priority_bound {Q : Type} (rank : Q → Nat) (flag : Q → Bool)
    (cap : Nat) (t : OriginTag Q) : priority rank flag cap t ≤ 2 * cap + 3 := by
  cases t with
  | live q =>
      have hb := rejectionBit_le_one (flag q)
      have hr : cap - rank q ≤ cap := Nat.sub_le _ _
      simp only [priority]
      omega
  | win => simp only [priority]; omega
  | lose => exact Nat.le_refl _

theorem priority_even_iff_mark {Q : Type} (rank : Q → Nat) (flag : Q → Bool)
    (cap : Nat) (t : OriginTag Q) :
    priority rank flag cap t % 2 = 0 ↔ liftedMark flag t := by
  cases t with
  | live q =>
      cases hflag : flag q <;>
        simp [priority, liftedMark, rejectionBit, hflag, Nat.add_mod, Nat.mul_mod]
  | win => simp [priority, liftedMark, Nat.add_mod, Nat.mul_mod]
  | lose => simp [priority, liftedMark, Nat.add_mod, Nat.mul_mod]

theorem priority_nondecreasing {Q : Type} (rank : Q → Nat) (flag : Q → Bool)
    (cap : Nat) (hbound : ∀ q, rank q ≤ cap) (t u : OriginTag Q)
    (hstep : RankedStep rank flag t u) :
    priority rank flag cap t ≤ priority rank flag cap u := by
  cases t with
  | win => cases u <;> simp_all [RankedStep, priority]
  | lose => cases u <;> simp_all [RankedStep, priority]
  | live q =>
      cases u with
      | win =>
          have hb := rejectionBit_le_one (flag q)
          have hr := Nat.sub_le cap (rank q)
          simp only [priority]
          omega
      | lose =>
          exact priority_bound rank flag cap (.live q)
      | live r =>
          change rank r < rank q ∨
            (rank r = rank q ∧ flag r = flag q) at hstep
          rcases hstep with hlt | ⟨hrank, hflag⟩
          · have hq := hbound q
            have hr := hbound r
            have hbq := rejectionBit_le_one (flag q)
            have hbr := rejectionBit_le_one (flag r)
            simp only [priority]
            omega
          · simpa only [priority, hrank, hflag] using
              (Nat.le_refl (2 * (cap - rank q) + rejectionBit (flag q)))

/-- Replacing the maximum rank by ANY dominating cap shifts every priority
by the same even number. This is a representation change, not an equality
between the two unshifted priority arrays. -/
theorem priority_cap_shift {Q : Type} (rank : Q → Nat) (flag : Q → Bool)
    (D H : Nat) (hDH : D ≤ H) (hbound : ∀ q, rank q ≤ D)
    (t : OriginTag Q) :
    priority rank flag H t = priority rank flag D t + 2 * (H - D) := by
  cases t with
  | live q =>
      have hq := hbound q
      simp only [priority]
      omega
  | win => simp only [priority]; omega
  | lose => simp only [priority]; omega

/-- This is the general recolouring interface. The concrete arena must still
supply `edgeRank`, `original_lifted`, and `past`. The latter includes plays
starting at auxiliaries; it may not be inferred just from rank descent. -/
theorem playwise_recolouring
    {Q V : Type} (rank : Q → Nat) (flag : Q → Bool)
    (cap : Nat) (hbound : ∀ q, rank q ≤ cap)
    (tag : V → OriginTag Q) (edge : V → V → Prop)
    (edgeRank : ∀ v w, edge v w → RankedStep rank flag (tag v) (tag w))
    (original : V → Prop)
    (original_lifted : ∀ v, original v → liftedMark flag (tag v))
    (play : Nat → V) (legal : ∀ n, edge (play n) (play (n + 1)))
    (window : Nat)
    (past : ∀ m, window ≤ m → liftedMark flag (tag (play m)) →
      ∃ k, k ≤ m ∧ m ≤ k + window ∧ original (play k)) :
    InfinitelyOften (fun n => original (play n)) ↔
      EventuallyEven (fun n => priority rank flag cap (tag (play n))) := by
  have hmarks := infinitelyOften_iff_of_bounded_past
    (fun n => original (play n)) (fun n => liftedMark flag (tag (play n)))
    window (fun n h => original_lifted (play n) h) past
  have hparity :
      InfinitelyOften (fun n => liftedMark flag (tag (play n))) ↔
      InfinitelyOften (fun n => priority rank flag cap (tag (play n)) % 2 = 0) := by
    constructor
    · intro h n
      obtain ⟨m, hm, hgood⟩ := h n
      exact ⟨m, hm, (priority_even_iff_mark rank flag cap (tag (play m))).mpr hgood⟩
    · intro h n
      obtain ⟨m, hm, hgood⟩ := h n
      exact ⟨m, hm, (priority_even_iff_mark rank flag cap (tag (play m))).mp hgood⟩
  have heven := eventuallyEven_iff_infinitelyOften_even (2 * cap + 3)
    (fun n => priority rank flag cap (tag (play n)))
    (fun n => priority_bound rank flag cap (tag (play n)))
    (fun n => priority_nondecreasing rank flag cap hbound _ _
      (edgeRank _ _ (legal n)))
  exact hmarks.trans (hparity.trans heven.symm)

end Path2
