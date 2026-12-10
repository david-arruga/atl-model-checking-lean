import Path2.IndexedProgram
import ACGFiniteProgramSupportCost

/-!
Use the prepared node array in the real transition/support preparation.
Evaluation, candidate generation and pruning run; no completed-support oracle
is supplied. Values match the existing ordered lists, including duplicates.

The bounds retain explicit prices for array operations, letter/resolve calls,
coalition complement and Finset primitives. They certify the counter of this
execution under that abstract primitive model, not backend machine prices.
The batch entry prepares the node table once and reuses it for all queries.
Producing the query list, CGS data, indexed graph and solver is outside it.
-/
namespace Path2.IndexedSupports

open ATLExecutable ACGExecutableTransition ACGFiniteEnumeration
open ACGFiniteSupportPreparationCost ACGFiniteProgramSupportCost IndexedProgram

variable {P Agt : Type} [Fintype Agt]
variable {p : Program P (CoalitionCode Agt)}

def supportTimed (a : ArrayPrices) (c : Prices) (t : Table p)
    (q : ProgramState p) (letter : P → Bool) :
    List (Finset (ACGFiniteEnumeration.ExecAtom p)) × Nat :=
  let s := schemaTimed a c.flip flipCoal t q
  let e := evaluateTimed c.letter c.resolve (resolveRef p) letter s.1
  let r := minimalSupportTimed c.union c.subset e.1
  (r.1, s.2 + e.2 + r.2 + 2)

theorem supportTimed_value (a : ArrayPrices) (c : Prices) (t : Table p)
    (q : ProgramState p) (letter : P → Bool) :
    (supportTimed a c t q letter).1 = programSupportList p q letter := by
  simp only [supportTimed, minimalSupportTimed_value, evaluateTimed_value,
    schemaTimed_value, programSupportList]

/-- Unlike the inherited budget, this contains no store-size factor. -/
def supportBudget (a : ArrayPrices) (c : Prices) : Nat :=
  103 + a.read + c.flip + 5 * c.letter + 5 * c.resolve + 2 * c.union + 8 * c.subset

theorem supportTimed_bound (a : ArrayPrices) (c : Prices) (t : Table p)
    (q : ProgramState p) (letter : P → Bool) :
    (supportTimed a c t q letter).2 ≤ supportBudget a c := by
  have hs := schemaTimed_cost a c.flip flipCoal t q
  have he := evaluateTimed_bound c.letter c.resolve (resolveRef p) letter
    (schemaTimed a c.flip flipCoal t q).1
  rw [schemaTimed_value] at he
  have he' := he.trans (Nat.mul_le_mul_left (c.letter + c.resolve + 3)
    (programSchema_size flipCoal p q))
  have hr := minimalSupportTimed_bound c.union c.subset
    (evaluateTimed c.letter c.resolve (resolveRef p) letter
      (schemaTimed a c.flip flipCoal t q).1).1
  simp only [evaluateTimed_value, schemaTimed_value] at hr
  have hsmall := supportBudget_emit_le c.union c.subset (resolveRef p) letter
    flipCoal negRef (stateRef q) (programNode p q)
  change ACGFiniteSupportPreparationCost.supportBudget c.union c.subset
    (evaluate (resolveRef p) letter (programSchema flipCoal p q)) ≤ _ at hsmall
  have hr' := hr.trans hsmall
  simp only [supportTimed, supportBudget, evaluateTimed_value, schemaTimed_value]
  omega

theorem supportTimed_mem_iff (a : ArrayPrices) (c : Prices) (t : Table p)
    (q : ProgramState p) (letter : P → Bool)
    (H : Finset (ACGFiniteEnumeration.ExecAtom p)) :
    H ∈ (supportTimed a c t q letter).1 ↔ H ∈ programSupports flipCoal p q letter := by
  rw [supportTimed_value, mem_programSupportList_iff]

/-- Query inputs retain their labels as actual callbacks; callback prices
remain explicit. Each recursive call shares the same prepared table. -/
def queryRowsTimed (a : ArrayPrices) (c : Prices) (t : Table p) :
    List (ProgramState p × (P → Bool)) →
      List (List (Finset (ACGFiniteEnumeration.ExecAtom p))) × Nat
  | [] => ([], 1)
  | (q, letter) :: qs =>
      let r := supportTimed a c t q letter
      let rest := queryRowsTimed a c t qs
      (r.1 :: rest.1, r.2 + rest.2 + 3)

theorem queryRowsTimed_value (a : ArrayPrices) (c : Prices) (t : Table p)
    (qs : List (ProgramState p × (P → Bool))) :
    (queryRowsTimed a c t qs).1 =
      qs.map (fun x => programSupportList p x.1 x.2) := by
  induction qs with
  | nil => rfl
  | cons x xs ih =>
      rcases x with ⟨q, letter⟩
      simp only [queryRowsTimed, supportTimed_value, ih, List.map_cons]

theorem queryRowsTimed_bound (a : ArrayPrices) (c : Prices) (t : Table p)
    (qs : List (ProgramState p × (P → Bool))) :
    (queryRowsTimed a c t qs).2 ≤ 1 + (supportBudget a c + 3) * qs.length := by
  induction qs with
  | nil => simp [queryRowsTimed]
  | cons x xs ih =>
      rcases x with ⟨q, letter⟩
      have h := supportTimed_bound a c t q letter
      simp only [queryRowsTimed, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

/-- Prepare once, share the table, then answer all supplied queries. -/
def prepareAndQueryTimed (a : ArrayPrices) (c : Prices)
    (p : Program P (CoalitionCode Agt)) (qs : List (ProgramState p × (P → Bool))) :
    List (List (Finset (ACGFiniteEnumeration.ExecAtom p))) × Nat :=
  let t := prepareTimed a p
  let r := queryRowsTimed a c t.1 qs
  (r.1, t.2 + r.2 + 1)

theorem prepareAndQueryTimed_value (a : ArrayPrices) (c : Prices)
    (p : Program P (CoalitionCode Agt)) (qs : List (ProgramState p × (P → Bool))) :
    (prepareAndQueryTimed a c p qs).1 =
      qs.map (fun x => programSupportList p x.1 x.2) := by
  simp only [prepareAndQueryTimed, queryRowsTimed_value]

theorem prepareAndQueryTimed_bound (a : ArrayPrices) (c : Prices)
    (p : Program P (CoalitionCode Agt)) (qs : List (ProgramState p × (P → Bool))) :
    (prepareAndQueryTimed a c p qs).2 ≤
      4 + (a.reserveCell + a.push + 3) * p.store.next +
        (supportBudget a c + 3) * qs.length := by
  have h := queryRowsTimed_bound a c (prepareTimed a p).1 qs
  simp only [prepareAndQueryTimed, prepareTimed_cost]
  omega

theorem compiled_prepareAndQueryTimed_bound (a : ArrayPrices) (c : Prices)
    (f : Input P (CoalitionCode Agt))
    (qs : List (ProgramState (compileInput f) × (P → Bool))) :
    (prepareAndQueryTimed a c (compileInput f) qs).2 ≤
      4 + (a.reserveCell + a.push + 3) * (2 * inputNodeCount f) +
        (supportBudget a c + 3) * qs.length := by
  have h := compileInput_linear_states f
  have hs : (compileInput f).store.next ≤ 2 * inputNodeCount f := by omega
  have hm := Nat.mul_le_mul_left (a.reserveCell + a.push + 3) hs
  have hb := prepareAndQueryTimed_bound a c (compileInput f) qs
  omega

end Path2.IndexedSupports
