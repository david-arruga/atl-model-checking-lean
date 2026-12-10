import Path2.OriginParentOffsets

/-! The reference successor lengths are proof-only weights. Bound their sum on
the canonical list locally, using the move-pair identity already established
for atom blocks. No maximum-outdegree multiplication is used. -/
namespace Path2.OriginEdgeMass

open ATLExecutable ACGFiniteEnumeration ACGFiniteMoveVolume OriginArena OriginSize

variable {P Agt S : Type}
variable (C : CGS P Agt S) (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

theorem supportBlock_mass (E : Listing C) (letter : S → P → Bool)
    (q : ProgramState p) (s : S) (H : Finset (OriginArena.ExecAtom p)) :
    rowMass C p E letter (OriginCanonical.supportBlock C p E q s H) ≤
      11 + 15 * jointMoveCount C s := by
  have hf : rowMass C p E letter
      ((OriginCanonical.atoms p q H).flatMap (OriginEnumeration.atomBlock C p E q s H)) ≤
      (OriginCanonical.atoms p q H).length * (1 + 3 * jointMoveCount C s) :=
    listWeight_flatMap_const_le _ _ _ _ (fun a _ => atomBlock_mass_le C p E letter q s H a)
  have ha := OriginCanonical.atoms_length_le p q H
  have hm := Nat.mul_le_mul_right (1 + 3 * jointMoveCount C s) ha
  have hs := supportAtoms_length_le p q H
  rw [OriginCanonical.supportBlock, rowMass_cons]
  simp only [OriginEnumeration.successorList, List.length_append, List.length_map,
    List.length_cons, List.length_nil]
  omega

theorem stateBlock_mass (E : Listing C) (letter : S → P → Bool)
    (q : ProgramState p) (s : S) :
    rowMass C p E letter (OriginCanonical.stateBlock C p E letter q s) ≤
      55 * jointMoveCount C s := by
  have hf : rowMass C p E letter
      ((OriginCanonical.supports p q (letter s)).flatMap (OriginCanonical.supportBlock C p E q s)) ≤
      (OriginCanonical.supports p q (letter s)).length * (11 + 15 * jointMoveCount C s) :=
    listWeight_flatMap_const_le _ _ _ _ (fun H _ => supportBlock_mass C p E letter q s H)
  have hh := OriginCanonical.supports_length_le p q (letter s)
  have hm := Nat.mul_le_mul_right (11 + 15 * jointMoveCount C s) hh
  have hr := ACGFiniteEnumerationSize.programSupportList_length_le_two p q (letter s)
  have hd := one_le_jointMoveCount C s
  rw [OriginCanonical.stateBlock, rowMass_cons]
  simp only [OriginEnumeration.successorList, List.length_append, List.length_map,
    List.length_cons, List.length_nil]
  omega

theorem vertices_mass (E : Listing C) (letter : S → P → Bool) :
    rowMass C p E letter (OriginCanonical.vertices C p E letter) ≤
      55 * (programStateList p).length * moveVolume C E + 2 := by
  let w := fun v => (OriginEnumeration.successorList C p E letter v).length
  have hs (s : S) :
      listWeight w ((programStateList p).flatMap
        (fun q => OriginCanonical.stateBlock C p E letter q s)) ≤
      (programStateList p).length * (55 * jointMoveCount C s) :=
    listWeight_flatMap_const_le w (programStateList p) _ _
      (fun q _ => stateBlock_mass C p E letter q s)
  have h := listWeight_flatMap_le w E.states
    (fun s => (programStateList p).flatMap (fun q => OriginCanonical.stateBlock C p E letter q s))
    (fun s => (programStateList p).length * (55 * jointMoveCount C s)) (fun s _ => hs s)
  rw [sum_map_mul, sum_map_mul] at h
  change listWeight w _ ≤ (programStateList p).length * (55 * moveVolume C E) at h
  change listWeight w (OriginCanonical.vertices C p E letter) ≤ _
  simp only [OriginCanonical.vertices, listWeight_append]
  have ht : listWeight w [.top, .bot] = 2 := by
    simp [w, listWeight, OriginEnumeration.successorList]
  rw [ht]
  nlinarith

end Path2.OriginEdgeMass
