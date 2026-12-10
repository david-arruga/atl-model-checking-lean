import Path2.DenseInputTable
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.FinRange

/-!
Concrete mixed-radix tuples. The first coordinate is least significant.
The runtime representation contains radix values and digits as nested pairs;
indexing never recomputes a suffix product or traverses a functional profile.
Counters use explicit arithmetic prices and fixed source record/control units.
They are not native-machine or bit-complexity certificates.
-/
namespace Path2.MixedRadix

def Radices : Nat → Type
  | 0 => PUnit
  | a + 1 => Nat × Radices a

def Profile : {a : Nat} → Radices a → Type
  | 0, _ => PUnit
  | a + 1, r => Fin r.1 × Profile (a := a) r.2

def volume : {a : Nat} → Radices a → Nat
  | 0, _ => 1
  | a + 1, r => volume (a := a) r.2 * r.1

structure Prices where
  multiply : Nat
  add : Nat
  divide : Nat
  modulo : Nat

def unitPrices : Prices := ⟨1, 1, 1, 1⟩

def volumeTimed (c : Prices) : {a : Nat} → Radices a → Nat × Nat
  | 0, _ => (1, 1)
  | a + 1, r =>
      let t := volumeTimed c (a := a) r.2
      (t.1 * r.1, t.2 + c.multiply + 3)

theorem volumeTimed_value (c : Prices) {a : Nat} (r : Radices a) :
    (volumeTimed c r).1 = volume r := by
  induction a with
  | zero => rfl
  | succ a ih => simp [volumeTimed, volume, ih]

theorem volumeTimed_cost (c : Prices) {a : Nat} (r : Radices a) :
    (volumeTimed c r).2 = 1 + (c.multiply + 3) * a := by
  induction a with
  | zero => rfl
  | succ a ih =>
      simp only [volumeTimed, ih, Nat.mul_add, Nat.mul_one]
      omega

def encodeTimed (c : Prices) : {a : Nat} → (r : Radices a) →
    Profile r → Fin (volume r) × Nat
  | 0, _, _ => (⟨0, by simp [volume]⟩, 1)
  | a + 1, r, p =>
      let t := encodeTimed c (a := a) r.2 p.2
      (finProdFinEquiv (t.1, p.1), t.2 + c.multiply + c.add + 4)

def decodeTimed (c : Prices) : {a : Nat} → (r : Radices a) →
    Fin (volume r) → Profile r × Nat
  | 0, _, _ => (PUnit.unit, 1)
  | a + 1, r, i =>
      let parts : Fin (volume r.2) × Fin r.1 := finProdFinEquiv.symm i
      let t := decodeTimed c (a := a) r.2 parts.1
      ((parts.2, t.1), t.2 + c.divide + c.modulo + 4)

def encode {a : Nat} (r : Radices a) (p : Profile r) : Fin (volume r) :=
  (encodeTimed unitPrices r p).1

def decode {a : Nat} (r : Radices a) (i : Fin (volume r)) : Profile r :=
  (decodeTimed unitPrices r i).1

theorem encodeTimed_value (c : Prices) {a : Nat} (r : Radices a) (p : Profile r) :
    (encodeTimed c r p).1 = encode r p := by
  induction a with
  | zero => rfl
  | succ a ih =>
      change finProdFinEquiv ((encodeTimed c r.2 p.2).1, p.1) =
        finProdFinEquiv (encode r.2 p.2, p.1)
      exact congrArg (fun x => finProdFinEquiv (x, p.1)) (ih r.2 p.2)

theorem decodeTimed_value (c : Prices) {a : Nat} (r : Radices a)
    (i : Fin (volume r)) : (decodeTimed c r i).1 = decode r i := by
  induction a with
  | zero => rfl
  | succ a ih =>
      simp only [decodeTimed, decode]
      exact congrArg (fun x => ((finProdFinEquiv.symm i).2, x))
        (ih r.2 (finProdFinEquiv.symm i).1)

theorem encodeTimed_cost (c : Prices) {a : Nat} (r : Radices a) (p : Profile r) :
    (encodeTimed c r p).2 = 1 + (c.multiply + c.add + 4) * a := by
  induction a with
  | zero => rfl
  | succ a ih =>
      simp only [encodeTimed, ih, Nat.mul_add, Nat.mul_one]
      omega

theorem decodeTimed_cost (c : Prices) {a : Nat} (r : Radices a)
    (i : Fin (volume r)) :
    (decodeTimed c r i).2 = 1 + (c.divide + c.modulo + 4) * a := by
  induction a with
  | zero => rfl
  | succ a ih =>
      simp only [decodeTimed, ih, Nat.mul_add, Nat.mul_one]
      omega

@[simp] theorem decode_encode {a : Nat} (r : Radices a) (p : Profile r) :
    decode r (encode r p) = p := by
  induction a with
  | zero =>
      change (PUnit.unit : PUnit) = p
      cases p
      rfl
  | succ a ih =>
      change ((finProdFinEquiv.symm (finProdFinEquiv (encode r.2 p.2, p.1))).2,
        decode r.2 (finProdFinEquiv.symm
          (finProdFinEquiv (encode r.2 p.2, p.1))).1) = p
      simp only [Equiv.symm_apply_apply, ih]
      exact Prod.ext rfl rfl

@[simp] theorem encode_decode {a : Nat} (r : Radices a) (i : Fin (volume r)) :
    encode r (decode r i) = i := by
  induction a with
  | zero =>
      apply Fin.ext
      have h := i.isLt
      change i.val < 1 at h
      change 0 = i.val
      omega
  | succ a ih =>
      change finProdFinEquiv (encode r.2 (decode r.2 (finProdFinEquiv.symm i).1),
        (finProdFinEquiv.symm i).2) = i
      rw [ih]
      exact finProdFinEquiv.apply_symm_apply i

def profileEquiv {a : Nat} (r : Radices a) : Profile r ≃ Fin (volume r) where
  toFun := encode r
  invFun := decode r
  left_inv := decode_encode r
  right_inv := encode_decode r

theorem encode_injective {a : Nat} (r : Radices a) : Function.Injective (encode r) :=
  (profileEquiv r).injective

theorem decode_injective {a : Nat} (r : Radices a) : Function.Injective (decode r) :=
  (profileEquiv r).symm.injective

/-- A complete concrete listing; its generation cost is not certified here. -/
def enumerate {a : Nat} (r : Radices a) : List (Profile r) :=
  (List.finRange (volume r)).map (decode r)

theorem enumerate_length {a : Nat} (r : Radices a) :
    (enumerate r).length = volume r := by simp [enumerate]

theorem enumerate_nodup {a : Nat} (r : Radices a) : (enumerate r).Nodup :=
  (List.nodup_finRange _).map (decode_injective r)

theorem enumerate_complete {a : Nat} (r : Radices a) (p : Profile r) :
    p ∈ enumerate r := by
  apply List.mem_map.mpr
  exact ⟨encode r p, List.mem_finRange _, decode_encode r p⟩

end Path2.MixedRadix
