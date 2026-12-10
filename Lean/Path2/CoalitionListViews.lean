import Path2.CoalitionAdapters

/-! Retained ordinary function views, built from actual concrete tuples. View
formation and evaluation have separate counters. Radix-coordinate functions
below are type/specification data; the runtime reader traverses the tuple. -/
namespace Path2.CoalitionListViews
open MixedRadix JointProfile CoalitionProfile ATLExecutable

/-- Specification of a radix coordinate, not a queried runtime callback. -/
def coordinate : {a : Nat} → Radices a → Fin a → Nat
  | 0, _, i => Fin.elim0 i
  | a + 1, r, i => Fin.cases r.1 (coordinate (a := a) r.2) i

theorem coordinate_radices {a : Nat} (d : Fin a → Nat) : coordinate (radices d) = d := by
  induction a with
  | zero => funext i; exact Fin.elim0 i
  | succ a ih =>
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · exact congrFun (ih (fun k => d k.succ)) j

theorem radices_coordinate {a : Nat} (r : Radices a) : radices (coordinate r) = r := by
  induction a with
  | zero => cases r; rfl
  | succ a ih => exact Prod.ext rfl (ih r.2)

abbrev Move {a : Nat} (r : Radices a) (m : Mask a) := Selected (coordinate r) (maskCode m)

def equiv {a : Nat} (r : Radices a) (m : Mask a) : Profile (CoalitionProfile.shape r m) ≃ Move r m :=
  (Equiv.cast (congrArg (fun x => Profile (CoalitionProfile.shape x m)) (radices_coordinate r).symm)).trans
    (moveEquiv (coordinate r) m)

def evalTimed {a : Nat} (r : Radices a) (m : Mask a) (p : Profile (CoalitionProfile.shape r m))
    (i : {i : Fin a // maskCode m i = true}) : Fin (coordinate r i.1) × Nat :=
  let digits := cast (congrArg (fun x => Profile (CoalitionProfile.shape x m)) (radices_coordinate r).symm) p
  let x := CoalitionAdapters.selectedTimed (coordinate r) m digits i
  (x.1, x.2 + 1)

theorem evalTimed_value {a : Nat} (r : Radices a) (m : Mask a)
    (p : Profile (CoalitionProfile.shape r m)) (i : {i : Fin a // maskCode m i = true}) :
    (evalTimed r m p i).1 = equiv r m p i := by
  exact CoalitionAdapters.selectedTimed_value (coordinate r) m
    (cast (congrArg (fun x => Profile (CoalitionProfile.shape x m)) (radices_coordinate r).symm) p) i

theorem evalTimed_cost {a : Nat} (r : Radices a) (m : Mask a)
    (p : Profile (CoalitionProfile.shape r m)) (i : {i : Fin a // maskCode m i = true}) :
    (evalTimed r m p i).2 = 5 + 3 * i.1.val := by
  simp only [evalTimed, CoalitionAdapters.selectedTimed_cost]
  omega

/-- Actual ordinary closure, retaining p; no coordinate is evaluated now. -/
def viewTimed {a : Nat} (r : Radices a) (m : Mask a) (p : Profile (CoalitionProfile.shape r m)) :
    Move r m × Nat := (fun i => (evalTimed r m p i).1, 1)

theorem viewTimed_value {a : Nat} (r : Radices a) (m : Mask a)
    (p : Profile (CoalitionProfile.shape r m)) : (viewTimed r m p).1 = equiv r m p := by
  funext i
  exact evalTimed_value r m p i

theorem viewTimed_cost {a : Nat} (r : Radices a) (m : Mask a)
    (p : Profile (CoalitionProfile.shape r m)) : (viewTimed r m p).2 = 1 := rfl

def listTimed {a : Nat} (r : Radices a) (m : Mask a) :
    List (Profile (CoalitionProfile.shape r m)) → List (Move r m) × Nat
  | [] => ([], 1)
  | p :: ps =>
      let head := viewTimed r m p
      let tail := listTimed r m ps
      (head.1 :: tail.1, head.2 + tail.2 + 3)

theorem listTimed_value {a : Nat} (r : Radices a) (m : Mask a)
    (xs : List (Profile (CoalitionProfile.shape r m))) :
    (listTimed r m xs).1 = xs.map (equiv r m) := by
  induction xs with
  | nil => rfl
  | cons p ps ih => simp only [listTimed, viewTimed_value, ih, List.map_cons]

theorem listTimed_cost {a : Nat} (r : Radices a) (m : Mask a)
    (xs : List (Profile (CoalitionProfile.shape r m))) : (listTimed r m xs).2 = 1 + 4 * xs.length := by
  induction xs with
  | nil => rfl
  | cons p ps ih => simp only [listTimed, viewTimed_cost, ih, List.length_cons]; omega

def maskEvalTimed {a : Nat} (m : Mask a) (i : Fin a) : Bool × Nat :=
  let x := MaskAdapters.readTimed m i
  (x.1, x.2 + 1)

def maskViewTimed {a : Nat} (m : Mask a) : CoalitionCode (Fin a) × Nat :=
  (fun i => (maskEvalTimed m i).1, 1)

theorem maskViewTimed_value {a : Nat} (m : Mask a) :
    (maskViewTimed m).1 = maskCode m := by
  funext i
  exact MaskAdapters.readTimed_value m i

theorem maskViewTimed_cost {a : Nat} (m : Mask a) : (maskViewTimed m).2 = 1 := rfl

theorem maskEvalTimed_cost {a : Nat} (m : Mask a) (i : Fin a) :
    (maskEvalTimed m i).2 = 4 + 3 * i.val := by
  simp only [maskEvalTimed, MaskAdapters.readTimed_cost]
  omega


def masksTimed {a : Nat} : List (Mask a) → List (CoalitionCode (Fin a)) × Nat
  | [] => ([], 1)
  | m :: ms =>
      let head := maskViewTimed m
      let tail := masksTimed ms
      (head.1 :: tail.1, head.2 + tail.2 + 3)

theorem masksTimed_value {a : Nat} (ms : List (Mask a)) :
    (masksTimed ms).1 = ms.map maskCode := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp only [masksTimed, maskViewTimed_value, ih, List.map_cons]

theorem masksTimed_cost {a : Nat} (ms : List (Mask a)) :
    (masksTimed ms).2 = 1 + 4 * ms.length := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp only [masksTimed, maskViewTimed_cost, ih, List.length_cons]; omega

private theorem moveEquiv_cast {a : Nat} (d e : Fin a → Nat) (h : d = e)
    (m : Mask a) (p : Profile (CoalitionProfile.shape (radices d) m)) :
    cast (congrArg (fun x => Selected x (maskCode m)) h) (moveEquiv d m p) =
      moveEquiv e m (cast (congrArg (fun x => Profile (CoalitionProfile.shape (radices x) m)) h) p) := by
  cases h
  rfl

private theorem profile_cast_loop {a : Nat} (r t : Radices a) (h : r = t)
    (k : t = r) (m : Mask a) (p : Profile (CoalitionProfile.shape r m)) :
    cast (congrArg (fun x => Profile (CoalitionProfile.shape x m)) k)
      (cast (congrArg (fun x => Profile (CoalitionProfile.shape x m)) h) p) = p := by
  cases h
  rfl

theorem equiv_radices {a : Nat} (d : Fin a → Nat) (m : Mask a)
    (p : Profile (CoalitionProfile.shape (radices d) m)) :
    cast (congrArg (fun x => Selected x (maskCode m)) (coordinate_radices d))
      (equiv (radices d) m p) = moveEquiv d m p := by
  have ht := moveEquiv_cast (coordinate (radices d)) d (coordinate_radices d) m
    (cast (congrArg (fun x => Profile (CoalitionProfile.shape x m)) (radices_coordinate (radices d)).symm) p)
  exact ht.trans (congrArg (moveEquiv d m)
    (profile_cast_loop _ _ (radices_coordinate (radices d)).symm
      (congrArg radices (coordinate_radices d)) m p))

end Path2.CoalitionListViews
