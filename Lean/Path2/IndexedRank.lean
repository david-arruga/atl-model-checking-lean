import Path2.IndexedProgram
import Path2.ProgramRank

/-! Compute semantic ranks and both acceptance bits once, from the actual
newest-first program rows. Each row uses at most two earlier array reads.
No formula denotation is evaluated by the executable code. Counters use the
explicit array prices and the existing fixed-word/record arithmetic model.
The default cell is used only by the total optional-read interface; program
queries are in range. Proof fields, including coalition denotations, erase. -/
namespace Path2.IndexedRank

open ATLExecutable ATLCompilation CompilerRank CompilerColouring

variable {P CC Agt : Type}

structure Cell where
  rank : Nat
  positive : Bool
  negative : Bool

def zero : Cell := ⟨0, false, false⟩

def readCell (a : Array Cell) (i : Nat) : Cell := (a[i]?).getD zero

def ofForm (f : Form P Agt) : Cell :=
  ⟨CompilerRank.rank f, acceptingFlag f, acceptingFlag (negate f)⟩

def evalCell (a : Array Cell) (n : Node P CC Ref) : Cell :=
  let r := match n with
    | .truth _ | .lit _ _ => 0
    | .next _ _ f | .globally _ _ f => 1 + (readCell a f.index).rank
    | .conj f g | .disj f g | .until _ _ f g =>
        1 + (readCell a f.index).rank + (readCell a g.index).rank
  ⟨r, acceptingBit n, acceptingBit (dualNode n)⟩

theorem evalCell_spec (coal : CC → Agt → Prop) (label : Ref → Form P Agt)
    (a : Array Cell) (n : Node P CC Ref)
    (h : ∀ r, (readCell a r.index).rank = CompilerRank.rank (label r)) :
    evalCell a n = ofForm (meaning coal label n) := by
  cases n with
  | truth b => cases b <;> simp [evalCell, ofForm, meaning, CompilerRank.rank,
      acceptingFlag, acceptingBit, dualNode, negate]
  | lit b x => cases b <;> simp [evalCell, ofForm, meaning, CompilerRank.rank,
      acceptingFlag, acceptingBit, dualNode, negate]
  | conj f g => simp [evalCell, ofForm, meaning, CompilerRank.rank,
      acceptingFlag, acceptingBit, dualNode, negate, h]
  | disj f g => simp [evalCell, ofForm, meaning, CompilerRank.rank,
      acceptingFlag, acceptingBit, dualNode, negate, h]
  | next b A f => cases b <;> simp [evalCell, ofForm, meaning, CompilerRank.rank,
      acceptingFlag, acceptingBit, dualNode, negate, h]
  | globally b A f => cases b <;> simp [evalCell, ofForm, meaning, CompilerRank.rank,
      acceptingFlag, acceptingBit, dualNode, negate, h]
  | «until» b A f g => cases b <;> simp [evalCell, ofForm, meaning, CompilerRank.rank,
      acceptingFlag, acceptingBit, dualNode, negate, h]

/-- Uniform budget covers two optional reads, arithmetic, flags and a push. -/
def rowUnit (c : IndexedProgram.ArrayPrices) : Nat := 2 * c.read + c.push + 20

def packTimed (c : IndexedProgram.ArrayPrices) (capacity : Nat) :
    List (Node P CC Ref) → Array Cell × Nat
  | [] => (Array.mkEmpty capacity, 1 + c.reserveCell * capacity)
  | n :: rows =>
      let r := packTimed c capacity rows
      (r.1.push (evalCell r.1 n), r.2 + rowUnit c)

theorem packTimed_size (c : IndexedProgram.ArrayPrices) (capacity : Nat)
    (rows : List (Node P CC Ref)) : (packTimed c capacity rows).1.size = rows.length := by
  induction rows with
  | nil => simp [packTimed]
  | cons n rows ih => simp [packTimed, ih]

theorem packTimed_spec (coal : CC → Agt → Prop) (c : IndexedProgram.ArrayPrices)
    (capacity : Nat) (rows : List (Node P CC Ref)) (i : Nat) :
    readCell (packTimed c capacity rows).1 i = ofForm (rowMeaning coal rows i) := by
  induction rows generalizing i with
  | nil => simp [packTimed, readCell, zero, rowMeaning, ofForm,
      CompilerRank.rank, acceptingFlag, negate]
  | cons n rows ih =>
      have he : evalCell (packTimed c capacity rows).1 n =
          ofForm (meaning coal (signedLabel (rowMeaning coal rows)) n) := by
        apply evalCell_spec
        intro r
        rw [ih]
        simp only [ofForm, signedLabel]
        split <;> simp only [rank_negate]
      simp only [packTimed, readCell, Array.getElem?_push, packTimed_size]
      by_cases hi : i = rows.length
      · simp only [hi, ↓reduceIte, Option.getD_some, rowMeaning]
        exact he
      · simp only [hi, ↓reduceIte]
        change readCell (packTimed c capacity rows).1 i = _
        rw [ih]
        simp only [rowMeaning, hi, ↓reduceIte]

theorem packTimed_cost (c : IndexedProgram.ArrayPrices) (capacity : Nat)
    (rows : List (Node P CC Ref)) :
    (packTimed c capacity rows).2 =
      1 + c.reserveCell * capacity + rowUnit c * rows.length := by
  induction rows with
  | nil => simp [packTimed]
  | cons n rows ih =>
      simp only [packTimed, ih, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

structure Table (coal : CC → Agt → Prop) (p : Program P CC) where
  data : Array Cell
  size_ok : data.size = p.store.next
  lookup_ok : ∀ i, readCell data i = ofForm (rowMeaning coal p.store.rows i)

def prepareTimed (coal : CC → Agt → Prop) (c : IndexedProgram.ArrayPrices)
    (p : Program P CC) : Table coal p × Nat :=
  let r := packTimed c p.store.next p.store.rows
  (⟨r.1, (packTimed_size c p.store.next p.store.rows).trans p.store.size_ok,
      packTimed_spec coal c p.store.next p.store.rows⟩, r.2 + 1)

theorem prepareTimed_cost (coal : CC → Agt → Prop) (c : IndexedProgram.ArrayPrices)
    (p : Program P CC) :
    (prepareTimed coal c p).2 = 2 + (c.reserveCell + rowUnit c) * p.store.next := by
  simp only [prepareTimed, packTimed_cost, p.store.size_ok, Nat.add_mul]
  omega

theorem prepareTimed_compiled_bound (coal : CC → Agt → Prop)
    (c : IndexedProgram.ArrayPrices) (f : Input P CC) :
    (prepareTimed coal c (compileInput f)).2 ≤
      2 + (c.reserveCell + rowUnit c) * (2 * inputNodeCount f) := by
  have h := compileInput_linear_states f
  have hr : (compileInput f).store.next ≤ 2 * inputNodeCount f := by omega
  rw [prepareTimed_cost]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hr) 2

def query {coal : CC → Agt → Prop} {p : Program P CC}
    (t : Table coal p) (q : ProgramState p) : Nat × Bool :=
  let r := t.data[q.1.val]'(by rw [t.size_ok]; exact q.1.isLt)
  (r.rank, if q.2 then r.negative else r.positive)

theorem query_spec {coal : CC → Agt → Prop} {p : Program P CC}
    (t : Table coal p) (q : ProgramState p) :
    query t q = (CompilerRank.rank (programLabel coal p q),
      acceptingFlag (programLabel coal p q)) := by
  have h := t.lookup_ok q.1.val
  unfold readCell at h
  rw [Array.getElem?_eq_getElem (by rw [t.size_ok]; exact q.1.isLt)] at h
  simp only [Option.getD_some] at h
  simp only [query, h, ofForm, programLabel, storeLabel, stateRef, signedLabel]
  by_cases hb : q.2 = true <;> simp [hb]

def queryTimed {coal : CC → Agt → Prop} {p : Program P CC}
    (c : IndexedProgram.ArrayPrices) (t : Table coal p) (q : ProgramState p) :
    (Nat × Bool) × Nat := (query t q, c.read + 5)

theorem queryTimed_value {coal : CC → Agt → Prop} {p : Program P CC}
    (c : IndexedProgram.ArrayPrices) (t : Table coal p) (q : ProgramState p) :
    (queryTimed c t q).1 = (CompilerRank.rank (programLabel coal p q),
      acceptingFlag (programLabel coal p q)) := query_spec t q

theorem queryTimed_cost {coal : CC → Agt → Prop} {p : Program P CC}
    (c : IndexedProgram.ArrayPrices) (t : Table coal p) (q : ProgramState p) :
    (queryTimed c t q).2 = c.read + 5 := rfl

end Path2.IndexedRank
