import Path2.CoalitionViewDirectory
import Path2.CoalitionTransition

/-! Prepared model operations for consumers retaining concrete masks/profiles.
The view directory already retains the original tuple caches. Reuse those
actual caches; do not rebuild tuples from arbitrary semantic functions.
All model primitives below use the established unit source-price convention.
The reference Listing is specification only and is never a runtime argument
of these operations. Its unpriced functional packing is not an implementation.
-/
namespace Path2.ConcreteModel
open MixedRadix CoalitionProfile ATLExecutable ACGFiniteMoves
open ACGFiniteEnumeration ACGFiniteMoveVolume

variable {P : Type} {a n : Nat} (C : CGS P (Fin a) (Fin n))

abbrev Move (s : Fin n) (mask : Mask a) :=
  Profile (CoalitionProfile.shape (JointProfile.shape C s) mask)

structure Table (raw : TransitionDirectory.Raw (Fin n) a n) where
  views : CoalitionViewDirectory.Table unitPrices raw
  transitions : TransitionDirectory.Table raw

def prepareTimed (raw : TransitionDirectory.Raw (Fin n) a n) : Table raw × Nat :=
  let views := CoalitionViewDirectory.prepareTimed unitPrices ⟨1, 1, 1⟩ 1 raw
  let transitions := TransitionDirectory.prepareTimed unitPrices ⟨1, 1, 1⟩ raw
  (⟨views.1, transitions.1⟩, views.2 + transitions.2 + 1)

theorem prepareTimed_bound {raw : TransitionDirectory.Raw (Fin n) a n}
    (h : TransitionDirectoryCGS.Represents C raw) (E : Listing C) :
    (prepareTimed raw).2 ≤
      7 + (43 + 21 * a + (51 + 32 * a) * 2 ^ a) * moveVolume C E := by
  have hv := CoalitionViewDirectoryCGS.prepareTimed_unit_linear C h E
  have ht := TransitionDirectoryCGS.prepareTimed_unit_linear C h E
  change _ + _ + 1 ≤ _
  ring_nf at hv ht ⊢
  omega

private theorem moves_cast (r t : Radices a) (h : r = t) (mask : Mask a) :
    cast (congrArg (fun x => List (Profile (CoalitionProfile.shape x mask))) h)
      (CoalitionEnumeration.movesTimed unitPrices r mask).1 =
      (CoalitionEnumeration.movesTimed unitPrices t mask).1 := by
  cases h
  rfl

def movesTimed {raw : TransitionDirectory.Raw (Fin n) a n}
    (h : TransitionDirectoryCGS.Represents C raw) (t : Table raw)
    (s : Fin n) (mask : Mask a) : List (Move C s mask) × Nat :=
  let row := CoalitionViewDirectory.lookup t.views s
  let answer := CoalitionCache.queryTimed ⟨1, 1, 1⟩ 1 row.cache.source mask
  let hs := (CoalitionViewDirectory.lookup_shape t.views s).trans (h.shape_eq s)
  (cast (congrArg (fun r => List (Profile (CoalitionProfile.shape r mask))) hs) answer.1,
    answer.2 + 5)

theorem movesTimed_value {raw : TransitionDirectory.Raw (Fin n) a n}
    (h : TransitionDirectoryCGS.Represents C raw) (t : Table raw)
    (s : Fin n) (mask : Mask a) :
    (movesTimed C h t s mask).1 =
      (CoalitionEnumeration.movesTimed unitPrices (JointProfile.shape C s) mask).1 := by
  let hs := (CoalitionViewDirectory.lookup_shape t.views s).trans (h.shape_eq s)
  exact (congrArg (cast (congrArg
    (fun r => List (Profile (CoalitionProfile.shape r mask))) hs))
    (CoalitionCache.queryTimed_value ⟨1, 1, 1⟩ 1
      (CoalitionViewDirectory.lookup t.views s).cache.source mask)).trans
        (moves_cast _ _ hs mask)

theorem movesTimed_cost {raw : TransitionDirectory.Raw (Fin n) a n}
    (h : TransitionDirectoryCGS.Represents C raw) (t : Table raw)
    (s : Fin n) (mask : Mask a) : (movesTimed C h t s mask).2 = 12 + 6 * a := by
  simp only [movesTimed, CoalitionCache.queryTimed_cost, unitPrices]
  omega

theorem movesTimed_rows {raw : TransitionDirectory.Raw (Fin n) a n}
    (h : TransitionDirectoryCGS.Represents C raw) (t : Table raw)
    (s : Fin n) (mask : Mask a) :
    (movesTimed C h t s mask).1.Nodup ∧
    (movesTimed C h t s mask).1.length =
      volume (CoalitionProfile.shape (JointProfile.shape C s) mask) ∧
    ∀ mu, mu ∈ (movesTimed C h t s mask).1 := by
  rw [movesTimed_value]
  exact ⟨CoalitionEnumeration.movesTimed_nodup _ _ _,
    CoalitionEnumeration.movesTimed_length _ _ _,
    CoalitionEnumeration.movesTimed_complete _ _ _⟩

theorem movesTimed_length_le {raw : TransitionDirectory.Raw (Fin n) a n}
    (h : TransitionDirectoryCGS.Represents C raw) (t : Table raw)
    (s : Fin n) (mask : Mask a) :
    (movesTimed C h t s mask).1.length ≤ jointMoveCount C s := by
  rw [(movesTimed_rows C h t s mask).2.1]
  have hv := shape_volume_le (JointProfile.shape C s) (cgs_positive C s) mask
  rwa [JointProfile.volume_eq_jointMoveCount] at hv

def transitionTimed {raw : TransitionDirectory.Raw (Fin n) a n}
    (h : TransitionDirectoryCGS.Represents C raw) (t : Table raw)
    (s : Fin n) (mask : Mask a) (mu : Move C s mask)
    (nu : Move C s (MaskAdapters.flip mask)) : Fin n × Nat :=
  CoalitionTransition.queryTimed C unitPrices ⟨1, 1, 1⟩ h t.transitions s mask mu nu

theorem transitionTimed_value {raw : TransitionDirectory.Raw (Fin n) a n}
    (h : TransitionDirectoryCGS.Represents C raw) (t : Table raw)
    (s : Fin n) (mask : Mask a) (mu : Move C s mask)
    (nu : Move C s (MaskAdapters.flip mask)) :
    (transitionTimed C h t s mask mu nu).1 =
      C.tau s (combineCodes C (maskCode mask) s
        (cgsMoveEquiv C s mask mu) (CoalitionAdapters.complementMove C s mask nu)) :=
  CoalitionTransition.queryTimed_value C unitPrices ⟨1, 1, 1⟩ h t.transitions s mask mu nu

theorem transitionTimed_bound {raw : TransitionDirectory.Raw (Fin n) a n}
    (h : TransitionDirectoryCGS.Represents C raw) (t : Table raw)
    (s : Fin n) (mask : Mask a) (mu : Move C s mask)
    (nu : Move C s (MaskAdapters.flip mask)) :
    (transitionTimed C h t s mask mu nu).2 ≤ 12 + 21 * a + 7 * a * a :=
  (CoalitionTransition.queryTimed_unit_correct_bound C h t.transitions s mask mu nu).2

/-- Proof-only agreement of list order, not a supplied runtime move callback. -/
def Aligned (E : Listing C) : Prop := ∀ s mask,
  E.moves (maskCode mask) s = CoalitionEnumeration.cgsMoves unitPrices C s mask

private theorem cast_nodup {X Y : Type} (h : X = Y) (xs : List X) (hn : xs.Nodup) :
    (cast (congrArg List h) xs).Nodup := by cases h; exact hn

private theorem cast_complete {X Y : Type} (h : X = Y) (xs : List X)
    (hc : ∀ x, x ∈ xs) : ∀ y, y ∈ cast (congrArg List h) xs := by cases h; exact hc

/-- Specification witness only. Consumers below never execute this Listing. -/
def referenceListing : Listing C where
  states := List.finRange n
  states_nodup := List.nodup_finRange n
  states_complete := List.mem_finRange
  coalitions := CoalitionEnumeration.coalitionCodes unitPrices a
  coalitions_nodup := CoalitionEnumeration.coalitionCodes_nodup unitPrices a
  coalitions_complete := CoalitionEnumeration.coalitionCodes_complete unitPrices
  moves := fun A s => cast (congrArg List
    (congrArg (fun B => CoalitionMoveCode C B s) (maskCode_packMask A)))
      (CoalitionEnumeration.cgsMoves unitPrices C s (packMask A))
  moves_nodup := fun A s => cast_nodup
    (congrArg (fun B => CoalitionMoveCode C B s) (maskCode_packMask A))
    _ (CoalitionEnumeration.cgsMoves_nodup _ _ _ _)
  moves_complete := fun A s => cast_complete
    (congrArg (fun B => CoalitionMoveCode C B s) (maskCode_packMask A))
    _ (CoalitionEnumeration.cgsMoves_complete _ _ _ _)

private theorem cgsMoves_cast (s : Fin n) (mask other : Mask a) (h : mask = other) :
    cast (congrArg (fun m => List (CoalitionMoveCode C (maskCode m) s)) h)
      (CoalitionEnumeration.cgsMoves unitPrices C s mask) =
      CoalitionEnumeration.cgsMoves unitPrices C s other := by
  cases h
  rfl

theorem referenceListing_aligned : Aligned C (referenceListing C) := by
  intro s mask
  exact cgsMoves_cast C s (packMask (maskCode mask)) mask (packMask_maskCode mask)

def moveCast (s : Fin n) {A B : CoalitionCode (Fin a)} (h : A = B)
    (mu : CoalitionMoveCode C A s) : CoalitionMoveCode C B s :=
  fun i => mu ⟨i.1, by rw [h]; exact i.2⟩

theorem moves_cast_map (E : Listing C) (s : Fin n)
    {A B : CoalitionCode (Fin a)} (h : A = B) :
    (E.moves A s).map (moveCast C s h) = E.moves B s := by
  cases h
  change (E.moves A s).map id = E.moves A s
  simp

theorem aligned_complement (E : Listing C) (he : Aligned C E)
    (s : Fin n) (mask : Mask a) :
    E.moves (flipCoal (maskCode mask)) s =
      ((CoalitionEnumeration.movesTimed unitPrices (JointProfile.shape C s)
        (MaskAdapters.flip mask)).1.map (CoalitionAdapters.complementMove C s mask)) := by
  rw [← moves_cast_map C E s (MaskAdapters.flip_code mask), he s (MaskAdapters.flip mask)]
  simp only [CoalitionEnumeration.cgsMoves, List.map_map]
  rfl

theorem movesTimed_semantic {raw : TransitionDirectory.Raw (Fin n) a n}
    (h : TransitionDirectoryCGS.Represents C raw) (t : Table raw)
    (E : Listing C) (he : Aligned C E) (s : Fin n) (mask : Mask a) :
    (movesTimed C h t s mask).1.map (cgsMoveEquiv C s mask) = E.moves (maskCode mask) s := by
  rw [movesTimed_value, he s mask]
  rfl

theorem movesTimed_complement {raw : TransitionDirectory.Raw (Fin n) a n}
    (h : TransitionDirectoryCGS.Represents C raw) (t : Table raw)
    (E : Listing C) (he : Aligned C E) (s : Fin n) (mask : Mask a) :
    (movesTimed C h t s (MaskAdapters.flip mask)).1.map
      (CoalitionAdapters.complementMove C s mask) = E.moves (flipCoal (maskCode mask)) s := by
  rw [movesTimed_value, aligned_complement C E he]

end Path2.ConcreteModel
