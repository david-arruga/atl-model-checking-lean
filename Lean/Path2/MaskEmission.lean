import Path2.MaskProgram
import Path2.ConcreteChoices

/-! Actual indexed node read, concrete complement and reference resolution.
Each returned cost is composed from the operations that produce its value.
Nat comparisons and bounded-size records use the inherited unit source model;
array primitives retain explicit prices. No machine/bit/heap bound is asserted.
Erasure is proof-only. The resulting concrete atoms can feed ConcreteChoices;
minimal-support construction and full origin installation remain separate. -/
namespace Path2.MaskEmission
open ATLExecutable CoalitionProfile ACGExecutableTransition ACGFiniteUsedAtoms
open ACGFiniteListCost

variable {P : Type} {a : Nat}

def emitTimed (self : Ref) : Node P (Mask a) Ref → Schema P (Mask a) Ref × Nat
  | .truth b => (.truth b, 12)
  | .lit b p => (.test b p, 12)
  | .conj f g => (.conj (.silent f) (.silent g), 12)
  | .disj f g => (.disj (.silent f) (.silent g), 12)
  | .next false m f => (.box f m, 12)
  | .next true m f =>
      let k := MaskAdapters.flipTimed m
      (.diamond (negRef f) k.1, k.2 + 12)
  | .globally false m f => (.conj (.silent f) (.box self m), 12)
  | .globally true m f =>
      let k := MaskAdapters.flipTimed m
      (.disj (.silent (negRef f)) (.diamond self k.1), k.2 + 12)
  | .until false m f g => (.disj (.silent g) (.conj (.silent f) (.box self m)), 12)
  | .until true m f g =>
      let k := MaskAdapters.flipTimed m
      (.conj (.silent (negRef g)) (.disj (.silent (negRef f)) (.diamond self k.1)), k.2 + 12)

theorem emitTimed_value (self : Ref) (n : Node P (Mask a) Ref) :
    (emitTimed self n).1 = emit MaskAdapters.flip negRef self n := by
  cases n with
  | truth b => rfl
  | lit b p => rfl
  | conj f g => rfl
  | disj f g => rfl
  | next b m f => cases b <;> rfl
  | globally b m f => cases b <;> rfl
  | «until» b m f g => cases b <;> rfl

theorem emitTimed_bound (self : Ref) (n : Node P (Mask a) Ref) :
    (emitTimed self n).2 ≤ 13 + 5 * a := by
  cases n with
  | truth b => simp [emitTimed] <;> omega
  | lit b p => simp [emitTimed] <;> omega
  | conj f g => simp [emitTimed] <;> omega
  | disj f g => simp [emitTimed] <;> omega
  | next b m f => cases b <;> simp [emitTimed, MaskAdapters.flipTimed_cost] <;> omega
  | globally b m f => cases b <;> simp [emitTimed, MaskAdapters.flipTimed_cost] <;> omega
  | «until» b m f g => cases b <;> simp [emitTimed, MaskAdapters.flipTimed_cost] <;> omega

variable (p : Program P (Mask a))

def schemaTimed (c : IndexedProgram.ArrayPrices) (t : IndexedProgram.Table p)
    (q : ProgramState p) : Schema P (Mask a) Ref × Nat :=
  let n := IndexedProgram.nodeTimed c t q
  let e := emitTimed (stateRef q) n.1
  (e.1, n.2 + e.2 + 1)

theorem schemaTimed_value (c : IndexedProgram.ArrayPrices) (t : IndexedProgram.Table p)
    (q : ProgramState p) :
    (schemaTimed p c t q).1 = programSchema MaskAdapters.flip p q := by
  simp only [schemaTimed, emitTimed_value, IndexedProgram.nodeTimed_value, programSchema]

theorem schemaTimed_bound (c : IndexedProgram.ArrayPrices) (t : IndexedProgram.Table p)
    (q : ProgramState p) : (schemaTimed p c t q).2 ≤ c.read + 19 + 5 * a := by
  have h := emitTimed_bound (stateRef q) (IndexedProgram.nodeTimed c t q).1
  simp only [schemaTimed, IndexedProgram.nodeTimed_cost]
  omega

theorem schemaTimed_erasure (c : IndexedProgram.ArrayPrices) (t : IndexedProgram.Table p)
    (q : ProgramState p) : PayloadMap.schema maskCode (schemaTimed p c t q).1 =
      programSchema flipCoal (MaskProgram.erased p) q := by
  rw [schemaTimed_value]
  exact PayloadMap.programSchema_map maskCode MaskAdapters.flip flipCoal
    MaskAdapters.flip_code p q

/-- One comparison and at most three fixed record/branch operations, including
the fallback. Proof fields and the bound proof erase. -/
def resolveTimed (r : Ref) : ProgramState p × Nat :=
  if h : r.index < p.store.next then ((⟨r.index, h⟩, r.negative), 4)
  else (initialState p, 4)

theorem resolveTimed_value (r : Ref) : (resolveTimed p r).1 = resolveRef p r := by
  by_cases h : r.index < p.store.next <;> simp [resolveTimed, resolveRef, h]

theorem resolveTimed_cost (r : Ref) : (resolveTimed p r).2 = 4 := by
  by_cases h : r.index < p.store.next <;> simp [resolveTimed, h]

def collectTimed : Schema P (Mask a) Ref → List (Atom (Mask a) (ProgramState p)) × Nat
  | .truth _ | .test _ _ => ([], 1)
  | .silent r =>
      let t := resolveTimed p r
      ([.silent t.1], t.2 + 2)
  | .box r m =>
      let t := resolveTimed p r
      ([.box t.1 m], t.2 + 2)
  | .diamond r m =>
      let t := resolveTimed p r
      ([.diamond t.1 m], t.2 + 2)
  | .conj f g | .disj f g =>
      let x := collectTimed f
      let y := collectTimed g
      let z := appendTimed x.1 y.1
      (z.1, x.2 + y.2 + z.2 + 3)

theorem collectTimed_eq (d : Schema P (Mask a) Ref) :
    collectTimed p d = PreparedOrigin.schemaAtomsTimed 4 (resolveRef p) d := by
  induction d <;>
    simp_all only [collectTimed, PreparedOrigin.schemaAtomsTimed, resolveTimed_value, resolveTimed_cost]

theorem collectTimed_value (d : Schema P (Mask a) Ref) :
    (collectTimed p d).1 = schemaAtomList (resolveRef p) d := by
  rw [collectTimed_eq, PreparedOrigin.schemaAtomsTimed_value]

theorem collectTimed_emit_bound (self : Ref) (n : Node P (Mask a) Ref) :
    (collectTimed p (emit MaskAdapters.flip negRef self n)).2 ≤ 60 := by
  rw [collectTimed_eq]
  exact PreparedOrigin.schemaAtomsTimed_emit_bound 4 (resolveRef p) MaskAdapters.flip negRef self n

def atomsTimed (c : IndexedProgram.ArrayPrices) (t : IndexedProgram.Table p)
    (q : ProgramState p) : List (Atom (Mask a) (ProgramState p)) × Nat :=
  let s := schemaTimed p c t q
  let atoms := collectTimed p s.1
  (atoms.1, s.2 + atoms.2 + 1)

theorem atomsTimed_value (c : IndexedProgram.ArrayPrices) (t : IndexedProgram.Table p)
    (q : ProgramState p) : (atomsTimed p c t q).1 =
      schemaAtomList (resolveRef p) (programSchema MaskAdapters.flip p q) := by
  simp only [atomsTimed, collectTimed_value, schemaTimed_value]

theorem atomsTimed_erasure (c : IndexedProgram.ArrayPrices) (t : IndexedProgram.Table p)
    (q : ProgramState p) :
    (atomsTimed p c t q).1.map (ConcreteChoices.atomErase (MaskProgram.erased p)) =
      schemaAtomList (resolveRef (MaskProgram.erased p))
        (programSchema flipCoal (MaskProgram.erased p) q) := by
  have he : ConcreteChoices.atomErase (MaskProgram.erased p) =
      PayloadMap.atom (Q := ProgramState p) maskCode := by
    funext x
    cases x <;> rfl
  have hr : resolveRef p = resolveRef (MaskProgram.erased p) := by
    funext r
    exact (PayloadMap.resolve_map maskCode p r).symm
  have hv := congrArg
    (fun xs : List (Atom (Mask a) (ProgramState p)) =>
      xs.map (ConcreteChoices.atomErase (MaskProgram.erased p)))
    (atomsTimed_value p c t q)
  have hemap := congrArg
    (fun f : Atom (Mask a) (ProgramState p) →
        Atom (CoalitionCode (Fin a)) (ProgramState p) =>
      (schemaAtomList (resolveRef p) (programSchema MaskAdapters.flip p q)).map f) he
  have hm := PayloadMap.atoms_map (Q := ProgramState p) maskCode
    (resolveRef p) (programSchema MaskAdapters.flip p q)
  have hs := congrArg
    (fun d : Schema P (CoalitionCode (Fin a)) Ref => schemaAtomList (resolveRef p) d)
    (PayloadMap.programSchema_map maskCode MaskAdapters.flip flipCoal
      MaskAdapters.flip_code p q)
  have hrmap := congrArg
    (fun resolve : Ref → ProgramState p =>
      schemaAtomList resolve (programSchema flipCoal (MaskProgram.erased p) q)) hr
  exact hv.trans (hemap.trans (hm.trans (hs.trans hrmap)))

theorem atomsTimed_length (c : IndexedProgram.ArrayPrices) (t : IndexedProgram.Table p)
    (q : ProgramState p) : (atomsTimed p c t q).1.length ≤ 5 := by
  rw [atomsTimed_value]
  exact (schemaAtomList_length_le_schemaSize (resolveRef p)
    (programSchema MaskAdapters.flip p q)).trans (programSchema_size MaskAdapters.flip p q)

theorem atomsTimed_bound (c : IndexedProgram.ArrayPrices) (t : IndexedProgram.Table p)
    (q : ProgramState p) : (atomsTimed p c t q).2 ≤ c.read + 80 + 5 * a := by
  have hs := schemaTimed_bound p c t q
  have ha := collectTimed_emit_bound p (stateRef q) (programNode p q)
  change (schemaTimed p c t q).2 + (collectTimed p (schemaTimed p c t q).1).2 + 1 ≤ _
  rw [schemaTimed_value]
  change (schemaTimed p c t q).2 +
    (collectTimed p (emit MaskAdapters.flip negRef (stateRef q) (programNode p q))).2 + 1 ≤ _
  omega

theorem atomsTimed_correct_cost (c : IndexedProgram.ArrayPrices) (t : IndexedProgram.Table p)
    (q : ProgramState p) :
    let result := atomsTimed p c t q
    result.1.map (ConcreteChoices.atomErase (MaskProgram.erased p)) =
      schemaAtomList (resolveRef (MaskProgram.erased p))
        (programSchema flipCoal (MaskProgram.erased p) q) ∧
      result.1.length ≤ 5 ∧ result.2 ≤ c.read + 80 + 5 * a :=
  ⟨atomsTimed_erasure p c t q, atomsTimed_length p c t q, atomsTimed_bound p c t q⟩

end Path2.MaskEmission
