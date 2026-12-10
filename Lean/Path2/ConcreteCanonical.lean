import Path2.MaskCanonical

/-! Concrete local vertex blocks. Runtime data retain list supports, mask atoms
and actual cached move tuples. Semantic functions and finite sets occur only
in the proof erasure, not in the constructing algorithm. The exact ordered
canonical reference block and its source-operation bound concern the same
returned value. Global numbering, edges and decision installation remain open. -/
namespace Path2.ConcreteCanonical
open ATLExecutable ACGExecutableTransition ACGFiniteEnumeration ACGFiniteMoves
open ACGFiniteMoveVolume ACGFiniteListCost ACGFinitePreparationPrimitives CoalitionProfile

variable {P : Type} {a n : Nat} (C : CGS P (Fin a) (Fin n))
variable (p : Program P (Mask a))

inductive Vertex (s : Fin n)
  | state
  | support (H : List (Atom (Mask a) (ProgramState p)))
  | atom (H : List (Atom (Mask a) (ProgramState p))) (x : Atom (Mask a) (ProgramState p))
  | choice (H : List (Atom (Mask a) (ProgramState p)))
      (v : ConcreteChoices.Choice C (MaskProgram.erased p) s)

def erase (q : ProgramState p) (s : Fin n) : Vertex C p s → OriginArena.Vertex C (MaskProgram.erased p)
  | .state => .state q s
  | .support H => .support q s (MaskSupports.supportErase p H)
  | .atom H x => .atom q s (MaskSupports.supportErase p H) (MaskCanonical.atomErase p x)
  | .choice H v => ConcreteChoices.erase C (MaskProgram.erased p) q s (MaskSupports.supportErase p H) v

variable {raw : TransitionDirectory.Raw (Fin n) a n}
variable (h : TransitionDirectoryCGS.Represents C raw) (model : ConcreteModel.Table raw)

def atomBlockTimed (s : Fin n) (H : List (Atom (Mask a) (ProgramState p)))
    (x : Atom (Mask a) (ProgramState p)) : List (Vertex C p s) × Nat :=
  let ch := ConcreteChoices.choiceTimed C (MaskProgram.erased p) h model s x
  let vs := mapTimed 1 (Vertex.choice H) ch.1
  (.atom H x :: vs.1, ch.2 + vs.2 + 2)

theorem atomBlockTimed_erasure (E : Listing C) (he : ConcreteModel.Aligned C E)
    (q : ProgramState p) (s : Fin n) (H : List (Atom (Mask a) (ProgramState p)))
    (x : Atom (Mask a) (ProgramState p)) :
    (atomBlockTimed C p h model s H x).1.map (erase C p q s) =
      OriginEnumeration.atomBlock C (MaskProgram.erased p) E q s
        (MaskSupports.supportErase p H) (MaskCanonical.atomErase p x) := by
  have hc := ConcreteChoices.choiceTimed_erase C (MaskProgram.erased p) h model E he q s
    (MaskSupports.supportErase p H) x
  simp only [atomBlockTimed, mapTimed_value, List.map_cons, List.map_map,
    OriginEnumeration.atomBlock]
  change OriginArena.Vertex.atom q s (MaskSupports.supportErase p H) (MaskCanonical.atomErase p x) ::
    (ConcreteChoices.choiceTimed C (MaskProgram.erased p) h model s x).1.map
      (ConcreteChoices.erase C (MaskProgram.erased p) q s (MaskSupports.supportErase p H)) = _
  erw [hc, MaskCanonical.atomErase_eq_choice]

theorem atomBlockTimed_length (s : Fin n) (H : List (Atom (Mask a) (ProgramState p)))
    (x : Atom (Mask a) (ProgramState p)) :
    (atomBlockTimed C p h model s H x).1.length ≤ 1 + jointMoveCount C s := by
  have hc := ConcreteChoices.choiceTimed_length_le C (MaskProgram.erased p) h model s x
  simp only [atomBlockTimed, List.length_cons, mapTimed_value, List.length_map]
  omega

theorem atomBlockTimed_bound (s : Fin n) (H : List (Atom (Mask a) (ProgramState p)))
    (x : Atom (Mask a) (ProgramState p)) :
    (atomBlockTimed C p h model s H x).2 ≤ (27 + 11 * a) * jointMoveCount C s := by
  have hc := ConcreteChoices.choiceTimed_bound C (MaskProgram.erased p) h model s x
  have hl := ConcreteChoices.choiceTimed_length_le C (MaskProgram.erased p) h model s x
  have hd := one_le_jointMoveCount C s
  simp only [atomBlockTimed, mapTimed_cost]
  nlinarith

def supportBlockTimed (s : Fin n) (r : MaskCanonical.Row p) : List (Vertex C p s) × Nat :=
  let vs := flatMapTimed (atomBlockTimed C p h model s r.1) r.2
  (.support r.1 :: vs.1, vs.2 + 2)

theorem supportBlockTimed_erasure (E : Listing C) (he : ConcreteModel.Aligned C E)
    (q : ProgramState p) (s : Fin n) (r : MaskCanonical.Row p) :
    (supportBlockTimed C p h model s r).1.map (erase C p q s) =
      OriginArena.Vertex.support q s (MaskSupports.supportErase p r.1) ::
        (r.2.map (MaskCanonical.atomErase p)).flatMap
          (OriginEnumeration.atomBlock C (MaskProgram.erased p) E q s
            (MaskSupports.supportErase p r.1)) := by
  simp only [supportBlockTimed, List.map_cons, flatMapTimed_value, List.map_flatMap,
    List.flatMap_map, erase, atomBlockTimed_erasure C p h model E he q s]

theorem supportBlockTimed_length (s : Fin n) (r : MaskCanonical.Row p)
    (hr : r.2.length ≤ 5) :
    (supportBlockTimed C p h model s r).1.length ≤ 11 * jointMoveCount C s := by
  have hf := CountedUnique.flatMap_length_bound
    (fun x => (atomBlockTimed C p h model s r.1 x).1) r.2 (1 + jointMoveCount C s)
    (fun x _ => atomBlockTimed_length C p h model s r.1 x)
  have hn := Nat.mul_le_mul_left (1 + jointMoveCount C s) hr
  have hd := one_le_jointMoveCount C s
  simp only [supportBlockTimed, List.length_cons, flatMapTimed_value]
  nlinarith

theorem supportBlockTimed_bound (s : Fin n) (r : MaskCanonical.Row p)
    (hr : r.2.length ≤ 5) :
    (supportBlockTimed C p h model s r).2 ≤ (188 + 55 * a) * jointMoveCount C s := by
  have hf := flatMapTimed_bound (atomBlockTimed C p h model s r.1)
    ((27 + 11 * a) * jointMoveCount C s) (1 + jointMoveCount C s) r.2
    (fun x _ => atomBlockTimed_bound C p h model s r.1 x)
    (fun x _ => atomBlockTimed_length C p h model s r.1 x)
  have hn := Nat.mul_le_mul_left
    ((27 + 11 * a) * jointMoveCount C s + 3 * (1 + jointMoveCount C s) + 4) hr
  have hd := one_le_jointMoveCount C s
  change _ + 2 ≤ _
  nlinarith

def stateBlockTimed (c : IndexedProgram.ArrayPrices) (t : IndexedProgram.Table p)
    (keyPrices : MixedRadix.Prices) (equal : Nat) (read : P → Bool × Nat)
    (q : ProgramState p) (s : Fin n) : List (Vertex C p s) × Nat :=
  let rows := MaskCanonical.rowsTimed p c t keyPrices equal read q
  let blocks := flatMapTimed (supportBlockTimed C p h model s) rows.1
  (.state :: blocks.1, rows.2 + blocks.2 + 2)

theorem stateBlockTimed_erasure (c : IndexedProgram.ArrayPrices) (t : IndexedProgram.Table p)
    (keyPrices : MixedRadix.Prices) (equal : Nat) (read : P → Bool × Nat)
    (E : Listing C) (he : ConcreteModel.Aligned C E) (q : ProgramState p) (s : Fin n) :
    (stateBlockTimed C p h model c t keyPrices equal read q s).1.map (erase C p q s) =
      OriginCanonical.stateBlock C (MaskProgram.erased p) E
        (fun _ x => (read x).1) q s := by
  have hr := MaskCanonical.rowsTimed_erasure p c t keyPrices equal read q
  let f : Finset (OriginArena.ExecAtom (MaskProgram.erased p)) ×
      List (OriginArena.ExecAtom (MaskProgram.erased p)) →
      List (OriginArena.Vertex C (MaskProgram.erased p)) :=
    fun r => .support q s r.1 :: r.2.flatMap
      (OriginEnumeration.atomBlock C (MaskProgram.erased p) E q s r.1)
  have hf := congrArg (fun xs => xs.flatMap f) hr
  have hc : ∀ xs : List (MaskCanonical.Row p),
      (xs.flatMap (fun r => (supportBlockTimed C p h model s r).1)).map (erase C p q s) =
        (xs.map (MaskCanonical.rowErase p)).flatMap f := by
    intro xs
    induction xs with
    | nil => rfl
    | cons r xs ih =>
        simp only [List.flatMap_cons, List.map_append, List.map_cons]
        exact congrArg₂ List.append (supportBlockTimed_erasure C p h model E he q s r) ih
  have href : ∀ xs : List (Finset (OriginArena.ExecAtom (MaskProgram.erased p))),
      (xs.map (fun H => (H, OriginCanonical.atoms (MaskProgram.erased p) q H))).flatMap f =
        xs.flatMap (OriginCanonical.supportBlock C (MaskProgram.erased p) E q s) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons H xs ih =>
        simp only [List.map_cons, List.flatMap_cons]
        exact congrArg₂ List.append rfl ih
  change OriginArena.Vertex.state q s ::
      (flatMapTimed (supportBlockTimed C p h model s)
        (MaskCanonical.rowsTimed p c t keyPrices equal read q).1).1.map (erase C p q s) =
    OriginArena.Vertex.state q s ::
      (OriginCanonical.supports (MaskProgram.erased p) q (fun x => (read x).1)).flatMap
        (OriginCanonical.supportBlock C (MaskProgram.erased p) E q s)
  erw [flatMapTimed_value]
  exact congrArg (List.cons (OriginArena.Vertex.state q s)) ((hc _).trans (hf.trans (href _)))

theorem stateBlockTimed_length (c : IndexedProgram.ArrayPrices) (t : IndexedProgram.Table p)
    (keyPrices : MixedRadix.Prices) (equal : Nat) (read : P → Bool × Nat)
    (q : ProgramState p) (s : Fin n) :
    (stateBlockTimed C p h model c t keyPrices equal read q s).1.length ≤
      23 * jointMoveCount C s := by
  have hs := MaskCanonical.rowsTimed_shape p c t keyPrices equal read q
  have hf := CountedUnique.flatMap_length_bound
    (fun r => (supportBlockTimed C p h model s r).1)
    (MaskCanonical.rowsTimed p c t keyPrices equal read q).1 (11 * jointMoveCount C s)
    (fun r hr => supportBlockTimed_length C p h model s r (hs.2 r hr).2)
  have hn := Nat.mul_le_mul_left (11 * jointMoveCount C s) hs.1
  have hd := one_le_jointMoveCount C s
  simp only [stateBlockTimed, List.length_cons, flatMapTimed_value]
  nlinarith

theorem stateBlockTimed_bound (c : IndexedProgram.ArrayPrices) (t : IndexedProgram.Table p)
    (keyPrices : MixedRadix.Prices) (equal : Nat) (read : P → Bool × Nat)
    (k : Nat) (hk : ∀ x, (read x).2 ≤ k) (q : ProgramState p) (s : Fin n) :
    (stateBlockTimed C p h model c t keyPrices equal read q s).2 ≤
      (MaskCanonical.rowsBudget c keyPrices equal a k + 453 + 110 * a) * jointMoveCount C s := by
  have hs := MaskCanonical.rowsTimed_shape p c t keyPrices equal read q
  have hc := MaskCanonical.rowsTimed_bound p c t keyPrices equal read k hk q
  have hf := flatMapTimed_bound (supportBlockTimed C p h model s)
    ((188 + 55 * a) * jointMoveCount C s) (11 * jointMoveCount C s)
    (MaskCanonical.rowsTimed p c t keyPrices equal read q).1
    (fun r hr => supportBlockTimed_bound C p h model s r (hs.2 r hr).2)
    (fun r hr => supportBlockTimed_length C p h model s r (hs.2 r hr).2)
  have hn := Nat.mul_le_mul_left
    ((188 + 55 * a) * jointMoveCount C s + 3 * (11 * jointMoveCount C s) + 4) hs.1
  have hd := Nat.mul_le_mul_left (MaskCanonical.rowsBudget c keyPrices equal a k + 11)
    (one_le_jointMoveCount C s)
  change _ + _ + 2 ≤ _
  nlinarith

theorem stateBlockTimed_erased_nodup (c : IndexedProgram.ArrayPrices) (t : IndexedProgram.Table p)
    (keyPrices : MixedRadix.Prices) (equal : Nat) (read : P → Bool × Nat)
    (E : Listing C) (he : ConcreteModel.Aligned C E) (q : ProgramState p) (s : Fin n) :
    ((stateBlockTimed C p h model c t keyPrices equal read q s).1.map (erase C p q s)).Nodup := by
  rw [stateBlockTimed_erasure C p h model c t keyPrices equal read E he q s]
  exact OriginCanonical.stateBlock_nodup C (MaskProgram.erased p) E (fun _ x => (read x).1) q s

theorem stateBlockTimed_correct_cost (c : IndexedProgram.ArrayPrices) (t : IndexedProgram.Table p)
    (keyPrices : MixedRadix.Prices) (equal : Nat) (read : P → Bool × Nat)
    (k : Nat) (hk : ∀ x, (read x).2 ≤ k) (E : Listing C) (he : ConcreteModel.Aligned C E)
    (q : ProgramState p) (s : Fin n) :
    let result := stateBlockTimed C p h model c t keyPrices equal read q s
    result.1.map (erase C p q s) = OriginCanonical.stateBlock C (MaskProgram.erased p) E
        (fun _ x => (read x).1) q s ∧
      (result.1.map (erase C p q s)).Nodup ∧ result.1.length ≤ 23 * jointMoveCount C s ∧
      result.2 ≤ (MaskCanonical.rowsBudget c keyPrices equal a k + 453 + 110 * a) * jointMoveCount C s :=
  ⟨stateBlockTimed_erasure C p h model c t keyPrices equal read E he q s,
    stateBlockTimed_erased_nodup C p h model c t keyPrices equal read E he q s,
    stateBlockTimed_length C p h model c t keyPrices equal read q s,
    stateBlockTimed_bound C p h model c t keyPrices equal read k hk q s⟩

end Path2.ConcreteCanonical
