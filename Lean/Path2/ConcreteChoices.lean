import Path2.ConcreteModel
import Path2.PreparedOrigin

/-! Local choice construction retains the actual mask and actual cached tuple.
Semantic function conversion is only the erasure used by refinement theorems.
The input is a concrete-mask atom, not an arbitrary inherited function atom.
Producing these atoms/supports from the compiled Program remains separate.
-/
namespace Path2.ConcreteChoices
open ATLExecutable ACGExecutableTransition ACGFiniteEnumeration ACGFiniteMoves
open ACGFiniteMoveVolume ACGFiniteListCost CoalitionProfile ConcreteModel

variable {P : Type} {a n : Nat} (C : CGS P (Fin a) (Fin n))
variable (p : Program P (CoalitionCode (Fin a)))

inductive Choice (s : Fin n)
  | box (target : ProgramState p) (mask : Mask a) (mu : Move C s mask)
  | diamond (target : ProgramState p) (mask : Mask a)
      (nu : Move C s (MaskAdapters.flip mask))

def atomErase : Atom (Mask a) (ProgramState p) → OriginArena.ExecAtom p
  | .silent q => .silent q
  | .box q mask => .box q (maskCode mask)
  | .diamond q mask => .diamond q (maskCode mask)

def erase (q : ProgramState p) (s : Fin n) (H : Finset (OriginArena.ExecAtom p)) :
    Choice C p s → OriginArena.Vertex C p
  | .box target mask mu => .boxChoice q s H target (maskCode mask) (cgsMoveEquiv C s mask mu)
  | .diamond target mask nu => .diaChoice q s H target (maskCode mask)
      (CoalitionAdapters.complementMove C s mask nu)

def choiceTimed {raw : TransitionDirectory.Raw (Fin n) a n}
    (h : TransitionDirectoryCGS.Represents C raw) (t : ConcreteModel.Table raw)
    (s : Fin n) : Atom (Mask a) (ProgramState p) → List (Choice C p s) × Nat
  | .silent _ => ([], 1)
  | .box target mask =>
      let moves := ConcreteModel.movesTimed C h t s mask
      let answer := mapTimed 1 (Choice.box target mask) moves.1
      (answer.1, moves.2 + answer.2 + 2)
  | .diamond target mask =>
      let complement := MaskAdapters.flipTimed mask
      let moves := ConcreteModel.movesTimed C h t s complement.1
      let answer := mapTimed 1 (Choice.diamond target mask) moves.1
      (answer.1, complement.2 + moves.2 + answer.2 + 2)

theorem choiceTimed_erase {raw : TransitionDirectory.Raw (Fin n) a n}
    (h : TransitionDirectoryCGS.Represents C raw) (t : ConcreteModel.Table raw)
    (E : Listing C) (he : Aligned C E) (q : ProgramState p) (s : Fin n)
    (H : Finset (OriginArena.ExecAtom p)) (x : Atom (Mask a) (ProgramState p)) :
    (choiceTimed C p h t s x).1.map (erase C p q s H) =
      OriginEnumeration.choiceVertices C p E q s H (atomErase p x) := by
  cases x with
  | silent target => rfl
  | box target mask =>
      have hm := movesTimed_semantic C h t E he s mask
      simp only [choiceTimed, mapTimed_value, List.map_map, atomErase,
        OriginEnumeration.choiceVertices]
      rw [← hm, List.map_map]
      rfl
  | diamond target mask =>
      have hm := movesTimed_complement C h t E he s mask
      have hv := mapTimed_value 1
        (fun nu : Move C s (MaskAdapters.flip mask) =>
          (Choice.diamond target mask nu : Choice C p s))
        (ConcreteModel.movesTimed C h t s (MaskAdapters.flip mask)).1
      change ((mapTimed 1 (fun nu : Move C s (MaskAdapters.flip mask) =>
        (Choice.diamond target mask nu : Choice C p s))
        (ConcreteModel.movesTimed C h t s (MaskAdapters.flip mask)).1).1.map (erase C p q s H)) =
          (E.moves (flipCoal (maskCode mask)) s).map
            (fun nu => OriginArena.Vertex.diaChoice q s H target (maskCode mask) nu)
      rw [hv, List.map_map, ← hm, List.map_map]
      rfl

theorem choiceTimed_refines {raw : TransitionDirectory.Raw (Fin n) a n}
    (h : TransitionDirectoryCGS.Represents C raw) (t : ConcreteModel.Table raw)
    (c : PreparedOrigin.Prices) (E : Listing C) (he : Aligned C E)
    (q : ProgramState p) (s : Fin n) (H : Finset (OriginArena.ExecAtom p))
    (x : Atom (Mask a) (ProgramState p)) :
    (choiceTimed C p h t s x).1.map (erase C p q s H) =
      (PreparedOrigin.choiceTimed C p c E q s H (atomErase p x)).1 := by
  rw [PreparedOrigin.choiceTimed_value]
  exact choiceTimed_erase C p h t E he q s H x

theorem choiceTimed_length_le {raw : TransitionDirectory.Raw (Fin n) a n}
    (h : TransitionDirectoryCGS.Represents C raw) (t : ConcreteModel.Table raw)
    (s : Fin n) (x : Atom (Mask a) (ProgramState p)) :
    (choiceTimed C p h t s x).1.length ≤ jointMoveCount C s := by
  cases x with
  | silent target => simp [choiceTimed]
  | box target mask =>
      simpa only [choiceTimed, mapTimed_value, List.length_map] using movesTimed_length_le C h t s mask
  | diamond target mask =>
      have hv := mapTimed_value 1
        (fun nu : Move C s (MaskAdapters.flip mask) =>
          (Choice.diamond target mask nu : Choice C p s))
        (ConcreteModel.movesTimed C h t s (MaskAdapters.flip mask)).1
      change (mapTimed 1 (fun nu : Move C s (MaskAdapters.flip mask) =>
        (Choice.diamond target mask nu : Choice C p s))
        (ConcreteModel.movesTimed C h t s (MaskAdapters.flip mask)).1).1.length ≤ _
      rw [hv, List.length_map]
      exact movesTimed_length_le C h t s (MaskAdapters.flip mask)

theorem choiceTimed_box_cost {raw : TransitionDirectory.Raw (Fin n) a n}
    (h : TransitionDirectoryCGS.Represents C raw) (t : ConcreteModel.Table raw)
    (s : Fin n) (target : ProgramState p) (mask : Mask a) :
    (choiceTimed C p h t s (.box target mask)).2 =
      15 + 6 * a + 4 * (ConcreteModel.movesTimed C h t s mask).1.length := by
  simp only [choiceTimed, mapTimed_cost, movesTimed_cost]
  omega

theorem choiceTimed_diamond_cost {raw : TransitionDirectory.Raw (Fin n) a n}
    (h : TransitionDirectoryCGS.Represents C raw) (t : ConcreteModel.Table raw)
    (s : Fin n) (target : ProgramState p) (mask : Mask a) :
    (choiceTimed C p h t s (.diamond target mask)).2 =
      16 + 11 * a + 4 * (ConcreteModel.movesTimed C h t s (MaskAdapters.flip mask)).1.length := by
  have hm := mapTimed_cost 1
    (fun nu : Move C s (MaskAdapters.flip mask) =>
      (Choice.diamond target mask nu : Choice C p s))
    (ConcreteModel.movesTimed C h t s (MaskAdapters.flip mask)).1
  change (MaskAdapters.flipTimed mask).2 +
    (ConcreteModel.movesTimed C h t s (MaskAdapters.flip mask)).2 +
    (mapTimed 1 (fun nu : Move C s (MaskAdapters.flip mask) =>
      (Choice.diamond target mask nu : Choice C p s))
      (ConcreteModel.movesTimed C h t s (MaskAdapters.flip mask)).1).2 + 2 = _
  rw [hm, movesTimed_cost, MaskAdapters.flipTimed_cost]
  omega

theorem choiceTimed_bound {raw : TransitionDirectory.Raw (Fin n) a n}
    (h : TransitionDirectoryCGS.Represents C raw) (t : ConcreteModel.Table raw)
    (s : Fin n) (x : Atom (Mask a) (ProgramState p)) :
    (choiceTimed C p h t s x).2 ≤ (20 + 11 * a) * jointMoveCount C s := by
  have hd := one_le_jointMoveCount C s
  have hc := Nat.mul_le_mul_left (16 + 11 * a) hd
  cases x with
  | silent target => simp only [choiceTimed]; nlinarith
  | box target mask =>
      have hm := Nat.mul_le_mul_left 4 (movesTimed_length_le C h t s mask)
      rw [choiceTimed_box_cost]
      nlinarith
  | diamond target mask =>
      have hm := Nat.mul_le_mul_left 4 (movesTimed_length_le C h t s (MaskAdapters.flip mask))
      rw [choiceTimed_diamond_cost]
      nlinarith

theorem choiceTimed_correct_cost {raw : TransitionDirectory.Raw (Fin n) a n}
    (h : TransitionDirectoryCGS.Represents C raw) (t : ConcreteModel.Table raw)
    (E : Listing C) (he : Aligned C E) (q : ProgramState p) (s : Fin n)
    (H : Finset (OriginArena.ExecAtom p)) (x : Atom (Mask a) (ProgramState p)) :
    (choiceTimed C p h t s x).1.map (erase C p q s H) =
      OriginEnumeration.choiceVertices C p E q s H (atomErase p x) ∧
    (choiceTimed C p h t s x).2 ≤ (20 + 11 * a) * jointMoveCount C s :=
  ⟨choiceTimed_erase C p h t E he q s H x, choiceTimed_bound C p h t s x⟩

end Path2.ConcreteChoices
