import Path2.OriginEnumeration
import ACGFiniteEnumerationSize
import ACGFiniteMoveVolume

/-!
Output-volume bounds for the concrete origin enumeration. The list lengths
include repeated entries, hence also bound the numbers of distinct vertices
and edges. These are not running-time claims for list operations or indexing.
The constants count the actual silent-atom and surrender/totalization cases.
-/
namespace Path2.OriginSize

open ATLExecutable ACGFiniteMoves ACGFiniteEnumeration ACGFiniteUsedAtoms
open ACGFiniteEnumerationSize ACGFiniteMoveVolume OriginArena OriginEnumeration

def listWeight {X : Type} (w : X → Nat) (xs : List X) : Nat := (xs.map w).sum

theorem listWeight_one {X : Type} (xs : List X) :
    listWeight (fun _ => 1) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp_all [listWeight, Nat.add_comm]

theorem listWeight_append {X : Type} (w : X → Nat) (xs ys : List X) :
    listWeight w (xs ++ ys) = listWeight w xs + listWeight w ys := by
  simp [listWeight, List.map_append, List.sum_append]

theorem sum_map_mul {X : Type} (xs : List X) (w : X → Nat) (k : Nat) :
    (xs.map (fun x => k * w x)).sum = k * (xs.map w).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add]

theorem listWeight_flatMap_le {X Y : Type} (w : Y → Nat) (xs : List X)
    (f : X → List Y) (bound : X → Nat)
    (h : ∀ x ∈ xs, listWeight w (f x) ≤ bound x) :
    listWeight w (xs.flatMap f) ≤ (xs.map bound).sum := by
  induction xs with
  | nil => simp [listWeight]
  | cons x xs ih =>
      simp only [List.flatMap_cons, listWeight_append, List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem listWeight_flatMap_const_le {X Y : Type} (w : Y → Nat) (xs : List X)
    (f : X → List Y) (bound : Nat)
    (h : ∀ x ∈ xs, listWeight w (f x) ≤ bound) :
    listWeight w (xs.flatMap f) ≤ xs.length * bound := by
  have hs : (xs.map (fun _ => bound)).sum = xs.length * bound := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih, Nat.add_mul, Nat.add_comm]
  exact (listWeight_flatMap_le w xs f (fun _ => bound) h).trans_eq hs

theorem flatMap_length_le {X Y : Type} (xs : List X) (f : X → List Y) (bound : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ bound) :
    (xs.flatMap f).length ≤ xs.length * bound := by
  have hh : ∀ x ∈ xs, listWeight (fun (_ : Y) => 1) (f x) ≤ bound := by
    simpa only [listWeight_one] using h
  simpa only [listWeight_one] using
    listWeight_flatMap_const_le (fun (_ : Y) => 1) xs f bound hh

variable {P Agt S : Type}
variable (C : CGS P Agt S) (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

theorem supportAtoms_length_le (q : ProgramState p) (H : Finset (OriginArena.ExecAtom p)) :
    (supportAtoms p q H).length ≤ 5 :=
  (List.length_filter_le _ _).trans (programState_usedAtoms_le_five p q)

theorem moves_length_le_joint (E : Listing C) (A : CoalitionCode Agt) (s : S) :
    (E.moves A s).length ≤ jointMoveCount C s := by
  rw [listing_moves_length C E A s]
  exact coalitionMoveCount_le_joint C A s

theorem choiceVertices_length_le (E : Listing C) (q : ProgramState p) (s : S)
    (H : Finset (OriginArena.ExecAtom p)) (a : OriginArena.ExecAtom p) :
    (choiceVertices C p E q s H a).length ≤ jointMoveCount C s := by
  cases a with
  | silent target => simp [choiceVertices]
  | box target A => simpa [choiceVertices] using moves_length_le_joint C E A s
  | diamond target A =>
      simpa [choiceVertices] using moves_length_le_joint C E (flipCoal A) s

theorem atomBlock_length_le (E : Listing C) (q : ProgramState p) (s : S)
    (H : Finset (OriginArena.ExecAtom p)) (a : OriginArena.ExecAtom p) :
    (atomBlock C p E q s H a).length ≤ 1 + jointMoveCount C s := by
  have h := choiceVertices_length_le C p E q s H a
  simp only [atomBlock, List.length_cons]
  omega

theorem supportBlock_length_le (E : Listing C) (q : ProgramState p) (s : S)
    (H : Finset (OriginArena.ExecAtom p)) :
    (supportBlock C p E q s H).length ≤ 1 + 5 * (1 + jointMoveCount C s) := by
  have hf := flatMap_length_le (supportAtoms p q H) (atomBlock C p E q s H)
    (1 + jointMoveCount C s) (fun a _ => atomBlock_length_le C p E q s H a)
  have hm := Nat.mul_le_mul_right (1 + jointMoveCount C s) (supportAtoms_length_le p q H)
  simp only [supportBlock, List.length_cons]
  omega

theorem stateBlock_length_le (E : Listing C) (letter : S → P → Bool)
    (q : ProgramState p) (s : S) :
    (stateBlock C p E letter q s).length ≤ 23 * jointMoveCount C s := by
  have hf := flatMap_length_le (programSupportList p q (letter s))
    (supportBlock C p E q s) (1 + 5 * (1 + jointMoveCount C s))
    (fun H _ => supportBlock_length_le C p E q s H)
  have hm := Nat.mul_le_mul_right (1 + 5 * (1 + jointMoveCount C s))
    (programSupportList_length_le_two p q (letter s))
  have hd := one_le_jointMoveCount C s
  simp only [stateBlock, List.length_cons]
  omega

/-- Aggregate a proved per-program-state/per-CGS-state block bound. -/
theorem vertices_weight_bound (E : Listing C) (letter : S → P → Bool)
    (w : Vertex C p → Nat) (k : Nat)
    (hblock : ∀ q s, listWeight w (stateBlock C p E letter q s) ≤ k * jointMoveCount C s)
    (hsinks : w .top + w .bot ≤ 2) :
    listWeight w (vertices C p E letter) ≤
      k * (programStateList p).length * moveVolume C E + 2 := by
  have hs (s : S) :
      listWeight w ((programStateList p).flatMap (fun q => stateBlock C p E letter q s)) ≤
        (programStateList p).length * (k * jointMoveCount C s) :=
    listWeight_flatMap_const_le w (programStateList p) _ _ (fun q _ => hblock q s)
  have h := listWeight_flatMap_le w E.states
    (fun s => (programStateList p).flatMap (fun q => stateBlock C p E letter q s))
    (fun s => (programStateList p).length * (k * jointMoveCount C s)) (fun s _ => hs s)
  rw [sum_map_mul, sum_map_mul] at h
  change listWeight w _ ≤ (programStateList p).length * (k * moveVolume C E) at h
  calc
    listWeight w (vertices C p E letter) =
        listWeight w (E.states.flatMap (fun s => (programStateList p).flatMap
          (fun q => stateBlock C p E letter q s))) + (w .top + w .bot) := by
            simp [vertices, listWeight_append, listWeight]
    _ ≤ (programStateList p).length * (k * moveVolume C E) + 2 := Nat.add_le_add h hsinks
    _ = k * (programStateList p).length * moveVolume C E + 2 := by ac_rfl

theorem vertices_length_le (E : Listing C) (letter : S → P → Bool) :
    (vertices C p E letter).length ≤
      23 * (programStateList p).length * moveVolume C E + 2 := by
  have h := vertices_weight_bound C p E letter (fun _ => 1) 23
    (fun q s => by simpa only [listWeight_one] using stateBlock_length_le C p E letter q s)
    (by decide)
  simpa only [listWeight_one] using h

def rowMass (E : Listing C) (letter : S → P → Bool) (xs : List (Vertex C p)) : Nat :=
  listWeight (fun v => (successorList C p E letter v).length) xs

theorem rowMass_cons (E : Listing C) (letter : S → P → Bool)
    (v : Vertex C p) (xs : List (Vertex C p)) :
    rowMass C p E letter (v :: xs) =
      (successorList C p E letter v).length + rowMass C p E letter xs := rfl

/-- The move-pair factorization bounds all response rows together; multiplying
the global maximum outdegree by every vertex would lose this linear bound. -/
theorem atomBlock_mass_le (E : Listing C) (letter : S → P → Bool)
    (q : ProgramState p) (s : S) (H : Finset (OriginArena.ExecAtom p))
    (a : OriginArena.ExecAtom p) :
    rowMass C p E letter (atomBlock C p E q s H a) ≤ 1 + 3 * jointMoveCount C s := by
  cases a with
  | silent target => simp [rowMass, listWeight, atomBlock, choiceVertices, successorList]
  | box target A =>
      have he : rowMass C p E letter (atomBlock C p E q s H (.box target A)) =
          (E.moves A s).length + 1 +
            (E.moves A s).length * ((E.moves (flipCoal A) s).length + 1) := by
        simp [rowMass, listWeight, atomBlock, choiceVertices, successorList,
          List.map_map, Function.comp_def, Nat.mul_comm]
      have hp := listing_moves_pair_eq_joint C E A s
      have hm := moves_length_le_joint C E A s
      rw [Nat.mul_add, Nat.mul_one] at he
      omega
  | diamond target A =>
      have he : rowMass C p E letter (atomBlock C p E q s H (.diamond target A)) =
          (E.moves (flipCoal A) s).length + 1 +
            (E.moves (flipCoal A) s).length * ((E.moves A s).length + 1) := by
        simp [rowMass, listWeight, atomBlock, choiceVertices, successorList,
          List.map_map, Function.comp_def, Nat.mul_comm]
      have hp : (E.moves (flipCoal A) s).length * (E.moves A s).length =
          jointMoveCount C s := by
        simpa only [Nat.mul_comm] using listing_moves_pair_eq_joint C E A s
      have hm := moves_length_le_joint C E (flipCoal A) s
      rw [Nat.mul_add, Nat.mul_one] at he
      omega

theorem supportBlock_mass_le (E : Listing C) (letter : S → P → Bool)
    (q : ProgramState p) (s : S) (H : Finset (OriginArena.ExecAtom p)) :
    rowMass C p E letter (supportBlock C p E q s H) ≤ 11 + 15 * jointMoveCount C s := by
  have hf : rowMass C p E letter ((supportAtoms p q H).flatMap (atomBlock C p E q s H)) ≤
      (supportAtoms p q H).length * (1 + 3 * jointMoveCount C s) :=
    listWeight_flatMap_const_le _ _ _ _ (fun a _ => atomBlock_mass_le C p E letter q s H a)
  have ha := supportAtoms_length_le p q H
  have hm := Nat.mul_le_mul_right (1 + 3 * jointMoveCount C s) ha
  rw [supportBlock, rowMass_cons]
  simp only [successorList, List.length_append, List.length_map, List.length_cons, List.length_nil]
  omega

theorem stateBlock_mass_le (E : Listing C) (letter : S → P → Bool)
    (q : ProgramState p) (s : S) :
    rowMass C p E letter (stateBlock C p E letter q s) ≤ 55 * jointMoveCount C s := by
  have hf : rowMass C p E letter
      ((programSupportList p q (letter s)).flatMap (supportBlock C p E q s)) ≤
        (programSupportList p q (letter s)).length * (11 + 15 * jointMoveCount C s) :=
    listWeight_flatMap_const_le _ _ _ _ (fun H _ => supportBlock_mass_le C p E letter q s H)
  have hh := programSupportList_length_le_two p q (letter s)
  have hm := Nat.mul_le_mul_right (11 + 15 * jointMoveCount C s) hh
  have hd := one_le_jointMoveCount C s
  rw [stateBlock, rowMass_cons]
  simp only [successorList, List.length_append, List.length_map, List.length_cons, List.length_nil]
  omega

theorem edges_length_eq_mass (E : Listing C) (letter : S → P → Bool) :
    (edges C p E letter).length = rowMass C p E letter (vertices C p E letter) := by
  simp [edges, rowMass, listWeight, List.length_flatMap]

theorem edges_length_le (E : Listing C) (letter : S → P → Bool) :
    (edges C p E letter).length ≤
      55 * (programStateList p).length * moveVolume C E + 2 := by
  rw [edges_length_eq_mass]
  exact vertices_weight_bound C p E letter
    (fun v => (successorList C p E letter v).length) 55
    (fun q s => stateBlock_mass_le C p E letter q s)
    (by simp [successorList])

theorem compiled_vertices_length_le (f : Input P (CoalitionCode Agt))
    (E : Listing C) (letter : S → P → Bool) :
    (vertices C (compileInput f) E letter).length ≤
      92 * inputNodeCount f * moveVolume C E + 2 := by
  have h := vertices_length_le C (compileInput f) E letter
  rw [programStateList_length] at h
  have hm := Nat.mul_le_mul_right (moveVolume C E)
    (Nat.mul_le_mul_left 23 (compileInput_linear_states f))
  calc
    _ ≤ 23 * (2 * (compileInput f).store.next) * moveVolume C E + 2 := h
    _ ≤ 23 * (4 * inputNodeCount f) * moveVolume C E + 2 := Nat.add_le_add_right hm 2
    _ = _ := by simp [← Nat.mul_assoc]

theorem compiled_edges_length_le (f : Input P (CoalitionCode Agt))
    (E : Listing C) (letter : S → P → Bool) :
    (edges C (compileInput f) E letter).length ≤
      220 * inputNodeCount f * moveVolume C E + 2 := by
  have h := edges_length_le C (compileInput f) E letter
  rw [programStateList_length] at h
  have hm := Nat.mul_le_mul_right (moveVolume C E)
    (Nat.mul_le_mul_left 55 (compileInput_linear_states f))
  calc
    _ ≤ 55 * (2 * (compileInput f).store.next) * moveVolume C E + 2 := h
    _ ≤ 55 * (4 * inputNodeCount f) * moveVolume C E + 2 := Nat.add_le_add_right hm 2
    _ = _ := by simp [← Nat.mul_assoc]

end Path2.OriginSize
