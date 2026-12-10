import Path2.MaskAtom
import Path2.ListSupports

/-! Actual candidate generation and pruning from the indexed concrete Program.
Conjunction shares each computed child list and uses counted list append for
raw supports. Internal atom duplicates are intentional; only proof erasure
forms finite sets. Filtering retains the reference candidate order/multiplicity.
The counted label callback is evaluated only at a test node. The same returned
supports carry both exact semantic correspondence and the local source bound.
Canonical vertex/edge/decision installation remains a separate stage. -/
namespace Path2.MaskSupports
open ATLExecutable ACGExecutableTransition ACGFiniteEnumeration
open ACGMinimalSupports ACGFiniteListCost ACGFinitePreparationPrimitives
open CoalitionProfile

variable {P : Type} {a : Nat}

def crossTimed {α : Type} (xs ys : List (List α)) : List (List α) × Nat :=
  flatMapTimed (fun H => traverseTimed (fun K => appendTimed H K) ys) xs

theorem crossTimed_value {α : Type} (xs ys : List (List α)) :
    (crossTimed xs ys).1 = xs.flatMap (fun H => ys.map (fun K => H ++ K)) := by
  simp [crossTimed, traverseTimed_value]

theorem crossTimed_erasure {α β : Type} [DecidableEq β] (e : α → β)
    (xs ys : List (List α)) :
    (crossTimed xs ys).1.map (ListSupports.erase e) =
      (xs.map (ListSupports.erase e)).flatMap
        (fun H => (ys.map (ListSupports.erase e)).map (fun K => H ∪ K)) := by
  simp [crossTimed_value, List.map_flatMap, List.flatMap_map, List.map_map,
    ListSupports.erase_append, Function.comp_def]

def candidateTimed (p : Program P (Mask a)) (read : P → Bool × Nat) :
    Schema P (Mask a) Ref → List (List (Atom (Mask a) (ProgramState p))) × Nat
  | .truth b => (if b then [[]] else [], 3)
  | .test b x =>
      let l := read x
      (if literalValue b l.1 then [[]] else [], l.2 + 3)
  | .silent r =>
      let q := MaskEmission.resolveTimed p r
      ([[.silent q.1]], q.2 + 3)
  | .box r m =>
      let q := MaskEmission.resolveTimed p r
      ([[.box q.1 m]], q.2 + 3)
  | .diamond r m =>
      let q := MaskEmission.resolveTimed p r
      ([[.diamond q.1 m]], q.2 + 3)
  | .conj f g =>
      let x := candidateTimed p read f
      let y := candidateTimed p read g
      let z := crossTimed x.1 y.1
      (z.1, x.2 + y.2 + z.2 + 3)
  | .disj f g =>
      let x := candidateTimed p read f
      let y := candidateTimed p read g
      let z := appendTimed x.1 y.1
      (z.1, x.2 + y.2 + z.2 + 3)

def supportErase (p : Program P (Mask a))
    (H : List (Atom (Mask a) (ProgramState p))) :
    Finset (Atom (CoalitionCode (Fin a)) (ProgramState p)) :=
  ListSupports.erase (PayloadMap.atom maskCode) H

theorem candidateTimed_erasure (p : Program P (Mask a)) (read : P → Bool × Nat)
    (d : Schema P (Mask a) Ref) :
    (candidateTimed p read d).1.map (supportErase p) =
      candidateList (evaluate (resolveRef p) (fun x => (read x).1)
        (PayloadMap.schema maskCode d)) := by
  classical
  induction d with
  | truth b => cases b <;> simp [candidateTimed, supportErase, ListSupports.erase,
      PayloadMap.schema, evaluate, candidateList]
  | test b x =>
      cases h : literalValue b (read x).1 <;>
        simp [candidateTimed, supportErase, ListSupports.erase,
          PayloadMap.schema, evaluate, candidateList, h]
  | silent r => simp [candidateTimed, MaskEmission.resolveTimed_value, supportErase,
      ListSupports.erase, PayloadMap.schema, PayloadMap.atom, evaluate, candidateList]
  | box r m => simp [candidateTimed, MaskEmission.resolveTimed_value, supportErase,
      ListSupports.erase, PayloadMap.schema, PayloadMap.atom, evaluate, candidateList]
  | diamond r m => simp [candidateTimed, MaskEmission.resolveTimed_value, supportErase,
      ListSupports.erase, PayloadMap.schema, PayloadMap.atom, evaluate, candidateList]
  | conj f g ihf ihg =>
      simp only [candidateTimed, PayloadMap.schema, evaluate, candidateList]
      change (crossTimed _ _).1.map (ListSupports.erase (PayloadMap.atom maskCode)) = _
      rw [crossTimed_erasure]
      change ((candidateTimed p read f).1.map (supportErase p)).flatMap
        (fun H => ((candidateTimed p read g).1.map (supportErase p)).map
          (fun K => H ∪ K)) = _
      rw [ihf, ihg]
  | disj f g ihf ihg =>
      simp only [candidateTimed, appendTimed_value, List.map_append,
        PayloadMap.schema, evaluate, candidateList, ihf, ihg]

/-- These shape bounds apply to the actual raw lists, before proof erasure. -/
theorem candidateTimed_emit_shape (p : Program P (Mask a)) (read : P → Bool × Nat)
    (self : Ref) (n : Node P (Mask a) Ref) :
    let xs := (candidateTimed p read (emit MaskAdapters.flip negRef self n)).1
    xs.length ≤ 2 ∧ ∀ H ∈ xs, H.length ≤ 2 := by
  cases n with
  | truth b => cases b <;> simp [emit, candidateTimed] <;> omega
  | lit b x =>
      cases h : literalValue b (read x).1 <;> simp [emit, candidateTimed, h]
  | conj f g => simp [emit, candidateTimed, crossTimed_value]
  | disj f g => simp [emit, candidateTimed]
  | next b m f => cases b <;> simp [emit, candidateTimed]
  | globally b m f => cases b <;> simp [emit, candidateTimed, crossTimed_value]
  | «until» b m f g => cases b <;> simp [emit, candidateTimed, crossTimed_value]

theorem candidateTimed_emit_bound (p : Program P (Mask a)) (read : P → Bool × Nat)
    (k : Nat) (hk : ∀ x, (read x).2 ≤ k)
    (self : Ref) (n : Node P (Mask a) Ref) :
    (candidateTimed p read (emit MaskAdapters.flip negRef self n)).2 ≤ 60 + k := by
  cases n with
  | truth b => cases b <;> simp [emit, candidateTimed] <;> omega
  | lit b x =>
      have h := hk x
      simp only [emit, candidateTimed]
      omega
  | conj f g =>
      simp [emit, candidateTimed, crossTimed, flatMapTimed, traverseTimed,
        appendTimed, MaskEmission.resolveTimed_cost] <;> omega
  | disj f g =>
      simp [emit, candidateTimed, appendTimed, MaskEmission.resolveTimed_cost] <;> omega
  | next b m f =>
      cases b <;> simp [emit, candidateTimed, MaskEmission.resolveTimed_cost] <;> omega
  | globally b m f =>
      cases b <;> simp [emit, candidateTimed, crossTimed, flatMapTimed, traverseTimed,
        appendTimed, MaskEmission.resolveTimed_cost] <;> omega
  | «until» b m f g =>
      cases b <;> simp [emit, candidateTimed, crossTimed, flatMapTimed, traverseTimed,
        appendTimed, MaskEmission.resolveTimed_cost] <;> omega

def supportsTimed (p : Program P (Mask a)) (c : IndexedProgram.ArrayPrices)
    (t : IndexedProgram.Table p) (keyPrices : MixedRadix.Prices) (equal : Nat)
    (read : P → Bool × Nat) (q : ProgramState p) :
    List (List (Atom (Mask a) (ProgramState p))) × Nat :=
  let s := MaskEmission.schemaTimed p c t q
  let xs := candidateTimed p read s.1
  let ys := ListSupports.pruneTimed (MaskAtom.equalTimed keyPrices equal) xs.1
  (ys.1, s.2 + xs.2 + ys.2 + 2)

theorem supportsTimed_erasure (p : Program P (Mask a)) (c : IndexedProgram.ArrayPrices)
    (t : IndexedProgram.Table p) (keyPrices : MixedRadix.Prices) (equal : Nat)
    (read : P → Bool × Nat) (q : ProgramState p) :
    (supportsTimed p c t keyPrices equal read q).1.map (supportErase p) =
      programSupportList (MaskProgram.erased p) q (fun x => (read x).1) := by
  classical
  have hp := ListSupports.pruneTimed_erasure (MaskAtom.equalTimed keyPrices equal)
    (PayloadMap.atom (Q := ProgramState p) maskCode)
    (MaskAtom.equalTimed_erasure keyPrices equal)
    (candidateTimed p read (MaskEmission.schemaTimed p c t q).1).1
  change (supportsTimed p c t keyPrices equal read q).1.map (supportErase p) = _ at hp
  have hc := candidateTimed_erasure p read (MaskEmission.schemaTimed p c t q).1
  rw [MaskEmission.schemaTimed_erasure] at hc
  have hr : resolveRef p = resolveRef (MaskProgram.erased p) := by
    funext r
    exact (PayloadMap.resolve_map maskCode p r).symm
  rw [hr] at hc
  change (candidateTimed p read (MaskEmission.schemaTimed p c t q).1).1.map
      (ListSupports.erase (PayloadMap.atom (Q := ProgramState p) maskCode)) = _ at hc
  rw [hc] at hp
  exact hp

theorem supportsTimed_shape (p : Program P (Mask a)) (c : IndexedProgram.ArrayPrices)
    (t : IndexedProgram.Table p) (keyPrices : MixedRadix.Prices) (equal : Nat)
    (read : P → Bool × Nat) (q : ProgramState p) :
    let xs := (supportsTimed p c t keyPrices equal read q).1
    xs.length ≤ 2 ∧ ∀ H ∈ xs, H.length ≤ 2 := by
  have hs := candidateTimed_emit_shape p read (stateRef q) (programNode p q)
  have hv := MaskEmission.schemaTimed_value p c t q
  change (MaskEmission.schemaTimed p c t q).1 =
    emit MaskAdapters.flip negRef (stateRef q) (programNode p q) at hv
  change ((ListSupports.pruneTimed (MaskAtom.equalTimed keyPrices equal)
      (candidateTimed p read (MaskEmission.schemaTimed p c t q).1).1).1).length ≤ 2 ∧ _
  rw [← hv] at hs
  exact ⟨(ListSupports.pruneTimed_length _ _).trans hs.1,
    ListSupports.pruneTimed_support_length _ _ 2 hs.2⟩

theorem supportsTimed_bound (p : Program P (Mask a)) (c : IndexedProgram.ArrayPrices)
    (t : IndexedProgram.Table p) (keyPrices : MixedRadix.Prices) (equal : Nat)
    (read : P → Bool × Nat) (k : Nat) (hk : ∀ x, (read x).2 ≤ k)
    (q : ProgramState p) :
    (supportsTimed p c t keyPrices equal read q).2 ≤
      c.read + 280 + 5 * a + k + 32 * MaskAtom.equalityBudget keyPrices equal a := by
  have hschema := MaskEmission.schemaTimed_bound p c t q
  have hcandidate := candidateTimed_emit_bound p read k hk (stateRef q) (programNode p q)
  have hshape := candidateTimed_emit_shape p read (stateRef q) (programNode p q)
  have hprune := ListSupports.pruneTimed_small_bound
    (MaskAtom.equalTimed keyPrices equal) (MaskAtom.equalityBudget keyPrices equal a)
    (MaskAtom.equalTimed_bound keyPrices equal)
    (candidateTimed p read (emit MaskAdapters.flip negRef (stateRef q) (programNode p q))).1
    hshape.1 hshape.2
  simp only [supportsTimed, MaskEmission.schemaTimed_value, programSchema]
  omega

theorem supportsTimed_correct_cost (p : Program P (Mask a))
    (c : IndexedProgram.ArrayPrices) (t : IndexedProgram.Table p)
    (keyPrices : MixedRadix.Prices) (equal : Nat) (read : P → Bool × Nat)
    (k : Nat) (hk : ∀ x, (read x).2 ≤ k) (q : ProgramState p) :
    let result := supportsTimed p c t keyPrices equal read q
    result.1.map (supportErase p) =
        programSupportList (MaskProgram.erased p) q (fun x => (read x).1) ∧
      result.1.length ≤ 2 ∧ (∀ H ∈ result.1, H.length ≤ 2) ∧
      result.2 ≤ c.read + 280 + 5 * a + k +
        32 * MaskAtom.equalityBudget keyPrices equal a :=
  ⟨supportsTimed_erasure p c t keyPrices equal read q,
    (supportsTimed_shape p c t keyPrices equal read q).1,
    (supportsTimed_shape p c t keyPrices equal read q).2,
    supportsTimed_bound p c t keyPrices equal read k hk q⟩

end Path2.MaskSupports
