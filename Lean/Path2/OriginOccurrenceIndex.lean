import Path2.PreparedOrigin

/-!
Assign consecutive identifiers to the actual generated list positions in one
traversal. Equal semantic vertices may occupy different positions: these are
OCCURRENCE addresses, not a canonical inverse map from OriginArena.Vertex.
No search for a vertex and no global deduplication is performed.

The next graph stage must choose valid destinations/representatives and prove
strategy transport if duplicate occurrences are retained. List getElem in
the specification below is not claimed to be constant-time executable lookup.
-/
namespace Path2.OriginOccurrenceIndex

open ATLExecutable ACGFiniteEnumeration ACGFiniteMoveVolume OriginArena

/-- Five units cover the list step, identifier increment, payload pair,
output cons and continuation overhead in the abstract record model. -/
def numberFromTimed {X : Type} : Nat → List X → List (Nat × X) × Nat
  | _, [] => ([], 1)
  | base, x :: xs =>
      let r := numberFromTimed (base + 1) xs
      ((base, x) :: r.1, r.2 + 5)

theorem numberFromTimed_erase {X : Type} (base : Nat) (xs : List X) :
    (numberFromTimed base xs).1.map Prod.snd = xs := by
  induction xs generalizing base with
  | nil => rfl
  | cons x xs ih => simp [numberFromTimed, ih]

theorem numberFromTimed_length {X : Type} (base : Nat) (xs : List X) :
    (numberFromTimed base xs).1.length = xs.length := by
  simpa only [List.length_map] using congrArg List.length (numberFromTimed_erase base xs)

theorem numberFromTimed_cost {X : Type} (base : Nat) (xs : List X) :
    (numberFromTimed base xs).2 = 1 + 5 * xs.length := by
  induction xs generalizing base with
  | nil => rfl
  | cons x xs ih => simp only [numberFromTimed, ih, List.length_cons]; omega

theorem numberFromTimed_getElem {X : Type} (base : Nat) (xs : List X) (i : Nat) :
    (numberFromTimed base xs).1[i]? = xs[i]?.map (fun x => (base + i, x)) := by
  induction xs generalizing base i with
  | nil => simp [numberFromTimed]
  | cons x xs ih =>
      cases i with
      | zero => simp [numberFromTimed]
      | succ i => simp [numberFromTimed, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

def address {n : Nat} (base : Nat) (i : Fin n) : Nat := base + i.val

theorem address_bounds {n : Nat} (base : Nat) (i : Fin n) :
    base ≤ address base i ∧ address base i < base + n := by
  simp only [address]
  omega

theorem address_injective {n : Nat} (base : Nat) :
    Function.Injective (address (n := n) base) := by
  intro i j h
  apply Fin.ext
  simp only [address] at h
  omega

theorem address_disjoint {n m : Nat} (base next : Nat) (h : base + n ≤ next)
    (i : Fin n) (j : Fin m) : address base i ≠ address next j := by
  simp only [address]
  omega

theorem numberFromTimed_at {X : Type} (base : Nat) (xs : List X) (i : Fin xs.length) :
    (numberFromTimed base xs).1[i.val]? = some (address base i, xs[i.val]) := by
  rw [numberFromTimed_getElem]
  simp [address, i.isLt]

variable {P Agt S : Type}
variable (C : CGS P Agt S) (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

def numberedVerticesTimed (c : PreparedOrigin.Prices) (E : Listing C)
    (letter : S → P → Bool) : List (Nat × Vertex C p) × Nat :=
  let v := PreparedOrigin.verticesTimed C p c E letter
  let r := numberFromTimed 0 v.1
  (r.1, v.2 + r.2 + 1)

theorem numberedVerticesTimed_erase (c : PreparedOrigin.Prices) (E : Listing C)
    (letter : S → P → Bool) :
    (numberedVerticesTimed C p c E letter).1.map Prod.snd =
      OriginEnumeration.vertices C p E letter := by
  simp only [numberedVerticesTimed, numberFromTimed_erase, PreparedOrigin.verticesTimed_value]

theorem numberedVerticesTimed_at (c : PreparedOrigin.Prices) (E : Listing C)
    (letter : S → P → Bool) (i : Nat) :
    (numberedVerticesTimed C p c E letter).1[i]? =
      (OriginEnumeration.vertices C p E letter)[i]?.map (fun v => (i, v)) := by
  simp only [numberedVerticesTimed, numberFromTimed_getElem, PreparedOrigin.verticesTimed_value,
    Nat.zero_add]

theorem numberedVerticesTimed_bound (c : PreparedOrigin.Prices) (E : Listing C)
    (letter : S → P → Bool) :
    (numberedVerticesTimed C p c E letter).2 ≤
      24 + (c.arrays.reserveCell + c.arrays.push + 19) * p.store.next +
        (5 + (PreparedOrigin.stateBlockBudget c + 326) * (programStateList p).length) *
          moveVolume C E := by
  have hc := PreparedOrigin.verticesTimed_bound C p c E letter
  have hl := OriginSize.vertices_length_le C p E letter
  simp only [numberedVerticesTimed, numberFromTimed_cost, PreparedOrigin.verticesTimed_value]
  nlinarith

theorem compiled_numberedVerticesTimed_bound (c : PreparedOrigin.Prices)
    (f : Input P (CoalitionCode Agt)) (E : Listing C) (letter : S → P → Bool) :
    (numberedVerticesTimed C (compileInput f) c E letter).2 ≤
      24 + (c.arrays.reserveCell + c.arrays.push + 19) * (2 * inputNodeCount f) +
        (5 + (PreparedOrigin.stateBlockBudget c + 326) * (4 * inputNodeCount f)) *
          moveVolume C E := by
  have h := numberedVerticesTimed_bound C (compileInput f) c E letter
  rw [ACGFiniteEnumerationSize.programStateList_length] at h
  have hq := compileInput_linear_states f
  have hr : (compileInput f).store.next ≤ 2 * inputNodeCount f := by omega
  have hmr := Nat.mul_le_mul_left (c.arrays.reserveCell + c.arrays.push + 19) hr
  have hmq := Nat.mul_le_mul_right (moveVolume C E)
    (Nat.add_le_add_left (Nat.mul_le_mul_left (PreparedOrigin.stateBlockBudget c + 326) hq) 5)
  omega

theorem one_le_moveVolume (E : Listing C) : 1 ≤ moveVolume C E := by
  have hm := E.states_complete C.s0
  have hl : 1 ≤ E.states.length := by
    cases h : E.states with
    | nil => simp [h] at hm
    | cons s ss => simp [h]
  exact hl.trans (states_length_le_moveVolume C E)

/-- Linear counted construction and occurrence numbering, for fixed primitive
prices. No index-search, successor-row or solver cost is hidden in this bound. -/
theorem compiled_numberedVerticesTimed_linear (c : PreparedOrigin.Prices)
    (f : Input P (CoalitionCode Agt)) (E : Listing C) (letter : S → P → Bool) :
    (numberedVerticesTimed C (compileInput f) c E letter).2 ≤
      24 + (2 * (c.arrays.reserveCell + c.arrays.push + 19) + 5 +
        4 * (PreparedOrigin.stateBlockBudget c + 326)) * inputNodeCount f * moveVolume C E := by
  have h := compiled_numberedVerticesTimed_bound C c f E letter
  have hN := inputNodeCount_pos f
  have hT := one_le_moveVolume C E
  have hp := Nat.mul_le_mul_left
    ((c.arrays.reserveCell + c.arrays.push + 19) * (2 * inputNodeCount f)) hT
  have ht := Nat.mul_le_mul_right (moveVolume C E) (Nat.mul_le_mul_left 5 hN)
  simp only [Nat.mul_one] at hp ht
  nlinarith

end Path2.OriginOccurrenceIndex
