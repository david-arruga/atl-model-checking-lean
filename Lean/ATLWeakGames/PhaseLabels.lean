import ATLWeakGames.IndexedSolverData

/-!
# Player assignments by vertex

An optional player label records which phase assigned the vertex. An absent value denotes a
vertex awaiting assignment.
-/
namespace ATLWeakGames.PhaseLabels

structure Table (n : Nat) where
  data : Array (Option Bool)
  size_ok : data.size = n

def read {n : Nat} (t : Table n) (i : Fin n) : Option Bool :=
  t.data[i.val]'(by rw [t.size_ok]; exact i.isLt)

def set {n : Nat} (t : Table n) (i : Fin n) (player : Bool) : Table n :=
  ⟨t.data.set i.val (some player) (by rw [t.size_ok]; exact i.isLt), by simp [t.size_ok]⟩

def emptyTimed (c : IndexedAdjacency.Prices) (n : Nat) : Table n × Nat :=
  (⟨Array.replicate n none, by simp⟩, 2 + c.initCell * n)

theorem read_empty (c : IndexedAdjacency.Prices) {n : Nat} (i : Fin n) :
    read (emptyTimed c n).1 i = none := by simp [read, emptyTimed]

theorem read_set {n : Nat} (t : Table n) (i j : Fin n) (player : Bool) :
    read (set t i player) j = if i = j then some player else read t j := by
  by_cases h : i = j
  · subst j; simp [set, read]
  · have hn : i.val ≠ j.val := fun he => h (Fin.ext he)
    simp only [set, read, if_neg h]
    exact Array.getElem_set_ne (by rw [t.size_ok]; exact i.isLt)
      (by rw [t.size_ok]; exact j.isLt) hn

theorem assigned_set {n : Nat} (t : Table n) (i j : Fin n) (player : Bool) :
    (∃ p, read (set t i player) j = some p) ↔ j = i ∨ ∃ p, read t j = some p := by
  rw [read_set]
  by_cases he : i = j
  · simp [he]
  · simp [he, Ne.symm he]

theorem read_none_iff {n : Nat} (t : Table n) (i : Fin n) :
    read t i = none ↔ ¬ ∃ p, read t i = some p := by
  cases h : read t i <;> simp

theorem emptyTimed_cost (c : IndexedAdjacency.Prices) (n : Nat) :
    (emptyTimed c n).2 = 2 + c.initCell * n := rfl

def queryTimed {n : Nat} (c : IndexedAdjacency.Prices) (t : Table n) (i : Fin n) :
    Option Bool × Nat := (read t i, c.read + 1)

theorem queryTimed_value {n : Nat} (c : IndexedAdjacency.Prices) (t : Table n) (i : Fin n) :
    (queryTimed c t i).1 = read t i := rfl

theorem queryTimed_cost {n : Nat} (c : IndexedAdjacency.Prices) (t : Table n) (i : Fin n) :
    (queryTimed c t i).2 = c.read + 1 := rfl

end ATLWeakGames.PhaseLabels
