import ATLExecutable
import Init.Data.Array.Lemmas
import Lean.Elab.Tactic.Omega

/-!
Prepare an array indexed by the compiler's existing allocation identifiers.
The newest-first source rows are visited once; returning from each recursive
call pushes its row after the older rows. No lookup, list length or append is
executed by the preparation loop. Capacity is the existing Store.next value.

The same computation returns its operation counter. reserveCell/push/read are
explicit ABSTRACT array primitive prices, not allocator or machine theorems.
Fixed-size record, Boolean and Nat operations use the inherited unit model.
Proof-only array/list observations do not contribute executable traversals.
-/
namespace Path2.IndexedProgram

open ATLExecutable

variable {P CC : Type}

structure ArrayPrices where
  reserveCell : Nat
  push : Nat
  read : Nat

/-- Reserve once at the base case, then fill in increasing allocation order. -/
def packRowsTimed (c : ArrayPrices) (capacity : Nat) :
    List (Node P CC Ref) → Array (Node P CC Ref) × Nat
  | [] => (Array.mkEmpty capacity, 1 + c.reserveCell * capacity)
  | n :: rows =>
      let r := packRowsTimed c capacity rows
      (r.1.push n, r.2 + c.push + 3)

theorem packRowsTimed_size (c : ArrayPrices) (capacity : Nat)
    (rows : List (Node P CC Ref)) :
    (packRowsTimed c capacity rows).1.size = rows.length := by
  induction rows with
  | nil => simp [packRowsTimed]
  | cons n rows ih => simp [packRowsTimed, ih]

theorem packRowsTimed_lookup (c : ArrayPrices) (capacity : Nat)
    (rows : List (Node P CC Ref)) (i : Nat) :
    (packRowsTimed c capacity rows).1[i]? = lookupRow rows i := by
  induction rows with
  | nil => simp [packRowsTimed, lookupRow]
  | cons n rows ih =>
      simp only [packRowsTimed, Array.getElem?_push, packRowsTimed_size, lookupRow, ih]

theorem packRowsTimed_cost (c : ArrayPrices) (capacity : Nat)
    (rows : List (Node P CC Ref)) :
    (packRowsTimed c capacity rows).2 =
      1 + c.reserveCell * capacity + (c.push + 3) * rows.length := by
  induction rows with
  | nil => simp [packRowsTimed]
  | cons n rows ih =>
      simp only [packRowsTimed, ih, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

/-- Every recursive suffix fitting in the reserved capacity also produces an
array whose logical size fits. This is not an allocator-capacity theorem. -/
theorem packRowsTimed_size_le_capacity (c : ArrayPrices) (capacity : Nat)
    (rows : List (Node P CC Ref)) (h : rows.length ≤ capacity) :
    (packRowsTimed c capacity rows).1.size ≤ capacity := by
  simpa only [packRowsTimed_size] using h

/-- The invariants refer to the original Program; all proof fields erase. -/
structure Table (p : Program P CC) where
  data : Array (Node P CC Ref)
  size_ok : data.size = p.store.next
  lookup_ok : ∀ i, data[i]? = lookupRow p.store.rows i

def prepareTimed (c : ArrayPrices) (p : Program P CC) : Table p × Nat :=
  let r := packRowsTimed c p.store.next p.store.rows
  (⟨r.1, (packRowsTimed_size c p.store.next p.store.rows).trans p.store.size_ok,
      packRowsTimed_lookup c p.store.next p.store.rows⟩, r.2 + 1)

theorem prepareTimed_cost (c : ArrayPrices) (p : Program P CC) :
    (prepareTimed c p).2 = 2 + (c.reserveCell + c.push + 3) * p.store.next := by
  simp only [prepareTimed, packRowsTimed_cost, p.store.size_ok, Nat.add_mul]
  omega

theorem prepareTimed_compiled_bound (c : ArrayPrices) (f : Input P CC) :
    (prepareTimed c (compileInput f)).2 ≤
      2 + (c.reserveCell + c.push + 3) * (2 * inputNodeCount f) := by
  have h := compileInput_linear_states f
  have hs : (compileInput f).store.next ≤ 2 * inputNodeCount f := by omega
  rw [prepareTimed_cost]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hs) 2

/-- One actual array read at a proved valid index, with no fallback node. -/
def base {p : Program P CC} (t : Table p) (i : Fin p.store.next) : Node P CC Ref :=
  t.data[i.val]'(by rw [t.size_ok]; exact i.isLt)

theorem base_eq {p : Program P CC} (t : Table p) (i : Fin p.store.next) :
    base t i = baseNode p.store i.val := by
  have h := t.lookup_ok i.val
  rw [Array.getElem?_eq_getElem (by rw [t.size_ok]; exact i.isLt),
    baseNode_lookup p.store i.val i.isLt] at h
  exact Option.some.inj h

def node {p : Program P CC} (t : Table p) (q : ProgramState p) : Node P CC Ref :=
  signedNode q.2 (base t q.1)

theorem node_eq {p : Program P CC} (t : Table p) (q : ProgramState p) :
    node t q = programNode p q := by
  simp only [node, base_eq, programNode]

def schema {p : Program P CC} (flip : CC → CC) (t : Table p)
    (q : ProgramState p) : Schema P CC Ref :=
  emit flip negRef (stateRef q) (node t q)

theorem schema_eq {p : Program P CC} (flip : CC → CC) (t : Table p)
    (q : ProgramState p) : schema flip t q = programSchema flip p q := by
  simp only [schema, node_eq, programSchema]

def accepting {p : Program P CC} (t : Table p) (q : ProgramState p) : Bool :=
  acceptingBit (node t q)

theorem accepting_eq {p : Program P CC} (t : Table p) (q : ProgramState p) :
    accepting t q = programAccepting p q := by
  simp only [accepting, node_eq, programAccepting]

def nodeTimed {p : Program P CC} (c : ArrayPrices) (t : Table p)
    (q : ProgramState p) : Node P CC Ref × Nat :=
  (node t q, c.read + 5)

theorem nodeTimed_value {p : Program P CC} (c : ArrayPrices) (t : Table p)
    (q : ProgramState p) : (nodeTimed c t q).1 = programNode p q := node_eq t q

theorem nodeTimed_cost {p : Program P CC} (c : ArrayPrices) (t : Table p)
    (q : ProgramState p) : (nodeTimed c t q).2 = c.read + 5 := rfl

/-- The emission charge is the same bounded-record charge as PATH1's
programSchemaTimed. Only its node lookup has changed. -/
def schemaTimed {p : Program P CC} (c : ArrayPrices) (kFlip : Nat)
    (flip : CC → CC) (t : Table p) (q : ProgramState p) : Schema P CC Ref × Nat :=
  let n := nodeTimed c t q
  (emit flip negRef (stateRef q) n.1, n.2 + 12 + kFlip)

theorem schemaTimed_value {p : Program P CC} (c : ArrayPrices) (kFlip : Nat)
    (flip : CC → CC) (t : Table p) (q : ProgramState p) :
    (schemaTimed c kFlip flip t q).1 = programSchema flip p q := by
  simp only [schemaTimed, nodeTimed_value, programSchema]

theorem schemaTimed_cost {p : Program P CC} (c : ArrayPrices) (kFlip : Nat)
    (flip : CC → CC) (t : Table p) (q : ProgramState p) :
    (schemaTimed c kFlip flip t q).2 = c.read + 17 + kFlip := by
  simp only [schemaTimed, nodeTimed_cost]

end Path2.IndexedProgram
