import Path2.MaskAdapters

/-! Counted evaluation of inherited selected-move views and packing of a
coalition/complement pair. Actual tuple reads feed the actual packed profile.
The generic bridge is quadratic in agent count, explicitly charged; it is
constant only under the fixed-agent contract. Proof casts erase. -/
namespace Path2.CoalitionAdapters
open MixedRadix JointProfile CoalitionProfile ATLExecutable ACGFiniteMoves
open ACGFiniteMoveVolume

def selectedTimed {a : Nat} (d : Fin a → Nat) (m : Mask a)
    (p : Profile (CoalitionProfile.shape (radices d) m))
    (i : {i : Fin a // maskCode m i = true}) : Fin (d i.1) × Nat :=
  let digits := cast (congrArg Profile (shape_radices d m)) p
  let x := ProfileAdapters.getTimed (fun j => if maskCode m j then d j else 1) digits i.1
  (⟨x.1.val, by simpa [i.2] using x.1.isLt⟩, x.2 + 2)

theorem selectedTimed_value {a : Nat} (d : Fin a → Nat) (m : Mask a)
    (p : Profile (CoalitionProfile.shape (radices d) m))
    (i : {i : Fin a // maskCode m i = true}) :
    (selectedTimed d m p i).1 = moveEquiv d m p i := by
  apply Fin.ext
  simp only [selectedTimed, ProfileAdapters.getTimed_value]
  rfl

theorem selectedTimed_cost {a : Nat} (d : Fin a → Nat) (m : Mask a)
    (p : Profile (CoalitionProfile.shape (radices d) m))
    (i : {i : Fin a // maskCode m i = true}) :
    (selectedTimed d m p i).2 = 4 + 3 * i.1.val := by
  simp only [selectedTimed, ProfileAdapters.getTimed_cost]
  omega

def viewTimed {a : Nat} (d : Fin a → Nat) (m : Mask a)
    (p : Profile (CoalitionProfile.shape (radices d) m)) :
    ((i : {i : Fin a // maskCode m i = true}) → Fin (d i.1) × Nat) × Nat :=
  (selectedTimed d m p, 1)

theorem viewTimed_value {a : Nat} (d : Fin a → Nat) (m : Mask a)
    (p : Profile (CoalitionProfile.shape (radices d) m)) :
    (fun i => ((viewTimed d m p).1 i).1) = moveEquiv d m p := by
  funext i
  exact selectedTimed_value d m p i

theorem viewTimed_cost {a : Nat} (d : Fin a → Nat) (m : Mask a)
    (p : Profile (CoalitionProfile.shape (radices d) m)) :
    (viewTimed d m p).2 = 1 := rfl

/-- Semantic reference only; the counted implementation is mergeReadTimed. -/
def mergeValue {a : Nat} (d : Fin a → Nat) (m : Mask a)
    (p : Profile (CoalitionProfile.shape (radices d) m))
    (q : Profile (CoalitionProfile.shape (radices d) (MaskAdapters.flip m)))
    (i : Fin a) : Fin (d i) :=
  if h : maskCode m i = true then moveEquiv d m p ⟨i, h⟩
  else moveEquiv d (MaskAdapters.flip m) q
    ⟨i, by simp [MaskAdapters.flip_code, flipCoal, h]⟩

def mergeReadTimed {a : Nat} (d : Fin a → Nat) (m : Mask a)
    (p : Profile (CoalitionProfile.shape (radices d) m))
    (q : Profile (CoalitionProfile.shape (radices d) (MaskAdapters.flip m)))
    (i : Fin a) : Fin (d i) × Nat :=
  let x := MaskAdapters.readTimed m i
  if h : x.1 = true then
    let y := selectedTimed d m p ⟨i, by rw [← MaskAdapters.readTimed_value]; exact h⟩
    (y.1, x.2 + y.2 + 3)
  else
    let y := selectedTimed d (MaskAdapters.flip m) q
      ⟨i, by
        rw [MaskAdapters.flip_code]
        change (!maskCode m i) = true
        have hn : maskCode m i ≠ true := by
          intro hi
          apply h
          exact (MaskAdapters.readTimed_value m i).trans hi
        cases hm : maskCode m i <;> simp_all⟩
    (y.1, x.2 + y.2 + 3)

theorem mergeReadTimed_value {a : Nat} (d : Fin a → Nat) (m : Mask a)
    (p : Profile (CoalitionProfile.shape (radices d) m))
    (q : Profile (CoalitionProfile.shape (radices d) (MaskAdapters.flip m))) (i : Fin a) :
    (mergeReadTimed d m p q i).1 = mergeValue d m p q i := by
  by_cases h : maskCode m i = true
  all_goals simp [mergeReadTimed, mergeValue, MaskAdapters.readTimed_value, selectedTimed_value, h]

theorem mergeReadTimed_cost {a : Nat} (d : Fin a → Nat) (m : Mask a)
    (p : Profile (CoalitionProfile.shape (radices d) m))
    (q : Profile (CoalitionProfile.shape (radices d) (MaskAdapters.flip m))) (i : Fin a) :
    (mergeReadTimed d m p q i).2 = 10 + 6 * i.val := by
  by_cases h : (MaskAdapters.readTimed m i).1 = true
  all_goals simp [mergeReadTimed, h, selectedTimed_cost, MaskAdapters.readTimed_cost] <;> omega

/-- Packs the returned coordinate values; no semantic merge is executed. -/
def combineTimed {a : Nat} (d : Fin a → Nat) (m : Mask a)
    (p : Profile (CoalitionProfile.shape (radices d) m))
    (q : Profile (CoalitionProfile.shape (radices d) (MaskAdapters.flip m))) :
    Profile (radices d) × Nat :=
  let t := ProfileAdapters.packTimed d (mergeReadTimed d m p q)
  (t.1, t.2 + 1)

theorem combineTimed_value {a : Nat} (d : Fin a → Nat) (m : Mask a)
    (p : Profile (CoalitionProfile.shape (radices d) m))
    (q : Profile (CoalitionProfile.shape (radices d) (MaskAdapters.flip m))) :
    (combineTimed d m p q).1 = pack d (mergeValue d m p q) := by
  unfold combineTimed
  rw [ProfileAdapters.packTimed_value]
  congr 1
  funext i
  exact mergeReadTimed_value d m p q i

theorem combineTimed_cost_le {a : Nat} (d : Fin a → Nat) (m : Mask a)
    (p : Profile (CoalitionProfile.shape (radices d) m))
    (q : Profile (CoalitionProfile.shape (radices d) (MaskAdapters.flip m))) :
    (combineTimed d m p q).2 ≤ 2 + 15 * a + 7 * a * a := by
  have ht := ProfileAdapters.packTimed_cost_le d (mergeReadTimed d m p q) (10 + 6 * a)
    (fun i => by rw [mergeReadTimed_cost]; have hi := i.isLt; omega)
  change _ + 1 ≤ _
  ring_nf at ht ⊢
  omega

variable {P S : Type} {a : Nat} (C : CGS P (Fin a) S) (s : S)

def complementMove (m : Mask a)
    (q : Profile (CoalitionProfile.shape (JointProfile.shape C s) (MaskAdapters.flip m))) :
    CoalitionMoveCode C (flipCoal (maskCode m)) s :=
  fun i => cgsMoveEquiv C s (MaskAdapters.flip m) q
    ⟨i.1, by rw [MaskAdapters.flip_code]; exact i.2⟩

theorem mergeValue_eq_merge (m : Mask a)
    (p : Profile (CoalitionProfile.shape (JointProfile.shape C s) m))
    (q : Profile (CoalitionProfile.shape (JointProfile.shape C s) (MaskAdapters.flip m))) :
    mergeValue (fun i => C.num_moves i s) m p q =
      mergeMoveCodes C (maskCode m) s (cgsMoveEquiv C s m p) (complementMove C s m q) := by
  funext i
  by_cases h : maskCode m i = true
  · simp [mergeValue, mergeMoveCodes, h, cgsMoveEquiv]
  · simp [mergeValue, mergeMoveCodes, h, complementMove, cgsMoveEquiv]

theorem combineTimed_eq_combine (m : Mask a)
    (p : Profile (CoalitionProfile.shape (JointProfile.shape C s) m))
    (q : Profile (CoalitionProfile.shape (JointProfile.shape C s) (MaskAdapters.flip m))) :
    (combineTimed (fun i => C.num_moves i s) m p q).1 =
      JointProfile.combine C s (maskCode m)
        (cgsMoveEquiv C s m p) (complementMove C s m q) := by
  rw [combineTimed_value, mergeValue_eq_merge]
  rfl

theorem combineTimed_decode (m : Mask a)
    (p : Profile (CoalitionProfile.shape (JointProfile.shape C s) m))
    (q : Profile (CoalitionProfile.shape (JointProfile.shape C s) (MaskAdapters.flip m))) :
    decodeDecision C s (combineTimed (fun i => C.num_moves i s) m p q).1 =
      combineCodes C (maskCode m) s (cgsMoveEquiv C s m p) (complementMove C s m q) := by
  rw [combineTimed_eq_combine, decode_combine]

end Path2.CoalitionAdapters
