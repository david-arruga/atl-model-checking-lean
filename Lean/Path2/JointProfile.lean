import Path2.MixedRadix
import ACGFiniteMoveVolume

/-!
Representation equivalence with the unchanged finite CGS semantics.
Agents use the explicit order Fin a. Packing a supplied functional profile
and forming its radix tuple are semantic adapters; their costs are not included
in the concrete-tuple index counter. The later input layer must construct them.
-/
namespace Path2.JointProfile
open MixedRadix ATLExecutable ACGFiniteMoves ACGFiniteMoveVolume

def radices : {a : Nat} → (Fin a → Nat) → Radices a
  | 0, _ => PUnit.unit
  | a + 1, d => (d 0, radices (a := a) (fun i => d i.succ))

def pack : {a : Nat} → (d : Fin a → Nat) →
    (∀ i, Fin (d i)) → Profile (radices d)
  | 0, _, _ => PUnit.unit
  | a + 1, d, p => (p 0, pack (a := a) (fun i => d i.succ) (fun i => p i.succ))

def unpack : {a : Nat} → (d : Fin a → Nat) →
    Profile (radices d) → (∀ i, Fin (d i))
  | 0, _, _ => fun i => Fin.elim0 i
  | a + 1, d, p => Fin.cases p.1 (unpack (a := a) (fun i => d i.succ) p.2)

@[simp] theorem unpack_pack {a : Nat} (d : Fin a → Nat) (p : ∀ i, Fin (d i)) :
    unpack d (pack d p) = p := by
  induction a with
  | zero => funext i; exact Fin.elim0 i
  | succ a ih =>
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · exact congrFun (ih (fun j => d j.succ) (fun j => p j.succ)) j

@[simp] theorem pack_unpack {a : Nat} (d : Fin a → Nat) (p : Profile (radices d)) :
    pack d (unpack d p) = p := by
  induction a with
  | zero =>
      change (PUnit.unit : PUnit) = p
      cases p
      rfl
  | succ a ih =>
      change (p.1, pack (fun i => d i.succ)
        (unpack (fun i => d i.succ) p.2)) = p
      exact Prod.ext rfl (ih (fun i => d i.succ) p.2)

def functionEquiv {a : Nat} (d : Fin a → Nat) :
    (∀ i, Fin (d i)) ≃ Profile (radices d) where
  toFun := pack d
  invFun := unpack d
  left_inv := unpack_pack d
  right_inv := pack_unpack d

variable {P S : Type} {a : Nat} (C : CGS P (Fin a) S) (s : S)

abbrev shape : Radices a := radices (fun i => C.num_moves i s)
abbrev Code := Profile (shape C s)

def toJoint (p : Code C s) : JointMoveCode C s :=
  unpack (fun i => C.num_moves i s) p

def ofJoint (p : JointMoveCode C s) : Code C s :=
  pack (fun i => C.num_moves i s) p

@[simp] theorem toJoint_ofJoint (p : JointMoveCode C s) :
    toJoint C s (ofJoint C s p) = p := unpack_pack _ p

@[simp] theorem ofJoint_toJoint (p : Code C s) :
    ofJoint C s (toJoint C s p) = p := pack_unpack _ p

def decodeDecision (p : Code C s) : JointDecision (Fin a) S C.num_moves s :=
  fun i => decodeLocal C i s (toJoint C s p i)

def combine (A : CoalitionCode (Fin a))
    (mu : CoalitionMoveCode C A s) (nu : CoalitionMoveCode C (flipCoal A) s) :
    Code C s := ofJoint C s (mergeMoveCodes C A s mu nu)

theorem decode_combine (A : CoalitionCode (Fin a))
    (mu : CoalitionMoveCode C A s) (nu : CoalitionMoveCode C (flipCoal A) s) :
    decodeDecision C s (combine C s A mu nu) = combineCodes C A s mu nu := by
  unfold decodeDecision combine
  rw [toJoint_ofJoint]
  funext i
  by_cases h : A i = true
  · simp [mergeMoveCodes, combineCodes, h]
  · simp [mergeMoveCodes, combineCodes, h]

/-- Exact thesis d_s, with no padded or missing joint profiles. -/
theorem volume_eq_jointMoveCount : volume (shape C s) = jointMoveCount C s := by
  have e : JointMoveCode C s ≃ Fin (volume (shape C s)) :=
    (functionEquiv (fun i => C.num_moves i s)).trans (profileEquiv (shape C s))
  have h := Fintype.card_congr e
  simpa [jointMoveCount] using h.symm

end Path2.JointProfile
