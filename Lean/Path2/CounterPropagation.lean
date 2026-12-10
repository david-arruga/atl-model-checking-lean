import Path2.WorkQueue
import Path2.RemainingCounters

/-! Concrete queue/counter propagation. Every processed predecessor occurrence
decrements its source once and requests it when owned by the chosen player or
when its residual counter reaches zero. Duplicate requests use queue marks.
This establishes residual bookkeeping and queue exhaustion, not yet equality
with a game attractor, a weak winning region, or the whole solver cost. -/
namespace Path2.CounterPropagation

open IndexedSolverData RemainingCounters

structure Prices where
  queue : WorkQueue.Prices
  counters : IndexedAdjacency.Prices
  owner : Nat
  rowRead : Nat

structure State (n : Nat) where
  queue : WorkQueue.Queue n
  counts : Degrees n

def visitBase (c : Prices) : Nat := c.counters.read + c.counters.write + c.owner + 9
def visitUnit (c : Prices) : Nat := visitBase c + WorkQueue.requestUnit c.queue
def arcUnit (c : Prices) : Nat := visitUnit c + 3

def visitTimed {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (s : State n) (i : Fin n) : State n × Nat :=
  let old := degree s.counts i
  let d := setDegree s.counts i (old - 1)
  if owner i = player ∨ old ≤ 1 then
    let q := WorkQueue.requestTimed c.queue s.queue i
    (⟨q.1, d⟩, visitBase c + q.2)
  else (⟨s.queue, d⟩, visitBase c)

theorem visitTimed_counts {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (s : State n) (i : Fin n) : (visitTimed c owner player s i).1.counts = decrement s.counts i := by
  by_cases h : owner i = player ∨ degree s.counts i ≤ 1 <;>
    simp [visitTimed, h, decrement]

theorem visitTimed_done {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (s : State n) (i : Fin n) :
    WorkQueue.done (visitTimed c owner player s i).1.queue = WorkQueue.done s.queue := by
  by_cases h : owner i = player ∨ degree s.counts i ≤ 1 <;>
    simp [visitTimed, h, WorkQueue.requestTimed_done]

theorem visitTimed_cursor {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (s : State n) (i : Fin n) : (visitTimed c owner player s i).1.queue.cursor = s.queue.cursor := by
  by_cases h : owner i = player ∨ degree s.counts i ≤ 1 <;>
    simp [visitTimed, h, WorkQueue.requestTimed_cursor]

theorem visitTimed_mem {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (s : State n) (i j : Fin n) :
    j ∈ (visitTimed c owner player s i).1.queue.items.toList ↔
      j ∈ s.queue.items.toList ∨ (j = i ∧ (owner i = player ∨ degree s.counts i ≤ 1)) := by
  by_cases h : owner i = player ∨ degree s.counts i ≤ 1
  · simp only [visitTimed, if_pos h]
    rw [WorkQueue.requestTimed_mem]
    simp only [h, and_true, or_comm]
  · simp [visitTimed, h]

theorem visitTimed_cost {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (s : State n) (i : Fin n) : (visitTimed c owner player s i).2 ≤ visitUnit c := by
  have h := WorkQueue.requestTimed_cost c.queue s.queue i
  by_cases hc : owner i = player ∨ degree s.counts i ≤ 1
  · simpa only [visitTimed, if_pos hc, visitUnit] using Nat.add_le_add_left h (visitBase c)
  · simp [visitTimed, hc, visitUnit]

def rowTimed {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool) :
    State n → (xs : List Nat) → (∀ j ∈ xs, j < n) → State n × Nat
  | s, [], _ => (s, 1)
  | s, j :: xs, h =>
      let r := visitTimed c owner player s ⟨j, h j (by simp)⟩
      let t := rowTimed c owner player r.1 xs (fun i hi => h i (by simp [hi]))
      (t.1, r.2 + t.2 + 3)

theorem rowTimed_degree {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (s : State n) (xs : List Nat) (h : ∀ j ∈ xs, j < n) (i : Fin n) :
    degree (rowTimed c owner player s xs h).1.counts i = degree s.counts i - xs.count i.val := by
  induction xs generalizing s with
  | nil => simp [rowTimed]
  | cons j xs ih =>
      let k : Fin n := ⟨j, h j (by simp)⟩
      change degree (rowTimed c owner player (visitTimed c owner player s k).1 xs _).1.counts i = _
      rw [ih, visitTimed_counts, decrement_read]
      by_cases he : k = i
      · have hv : j = i.val := congrArg Fin.val he
        simp only [if_pos he, hv, List.count_cons_self]
        omega
      · have hv : j ≠ i.val := fun hval => he (Fin.ext hval)
        simp [he, hv, Ne.symm hv, List.count_cons]

theorem rowTimed_done {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (s : State n) (xs : List Nat) (h : ∀ j ∈ xs, j < n) :
    WorkQueue.done (rowTimed c owner player s xs h).1.queue = WorkQueue.done s.queue := by
  induction xs generalizing s with
  | nil => rfl
  | cons j xs ih => simp only [rowTimed, ih, visitTimed_done]

theorem rowTimed_cursor {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (s : State n) (xs : List Nat) (h : ∀ j ∈ xs, j < n) :
    (rowTimed c owner player s xs h).1.queue.cursor = s.queue.cursor := by
  induction xs generalizing s with
  | nil => rfl
  | cons j xs ih => simp only [rowTimed, ih, visitTimed_cursor]

theorem rowTimed_cost {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (s : State n) (xs : List Nat) (h : ∀ j ∈ xs, j < n) :
    (rowTimed c owner player s xs h).2 ≤ 1 + arcUnit c * xs.length := by
  induction xs generalizing s with
  | nil => simp [rowTimed]
  | cons j xs ih =>
      let k : Fin n := ⟨j, h j (by simp)⟩
      have ht := ih (visitTimed c owner player s k).1 (fun i hi => h i (by simp [hi]))
      have hv := visitTimed_cost c owner player s k
      change (visitTimed c owner player s k).2 +
        (rowTimed c owner player (visitTimed c owner player s k).1 xs _).2 + 3 ≤ _
      simp only [List.length_cons, arcUnit, Nat.mul_add, Nat.mul_one] at *
      omega

def Invariant {n : Nat} (out : IndexedAdjacency.Rows n) (s : State n) : Prop :=
  ∀ i, degree s.counts i =
    remaining (IndexedAdjacency.read out i) ((WorkQueue.done s.queue).map Fin.val)

def stepTimed {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (pred : IndexedAdjacency.Rows n) (hp : Bounded pred) (s : State n) :
    (Option (Fin n) × State n) × Nat :=
  let r := WorkQueue.popTimed c.queue s.queue
  let t : State n := ⟨r.1.2, s.counts⟩
  match r.1.1 with
  | none => ((none, t), r.2 + 1)
  | some j =>
      let u := rowTimed c owner player t (IndexedAdjacency.read pred j) (hp j)
      ((some j, u.1), r.2 + c.rowRead + u.2 + 2)

theorem stepTimed_tag {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (pred : IndexedAdjacency.Rows n) (hp : Bounded pred) (s : State n) :
    (stepTimed c owner player pred hp s).1.1 = (WorkQueue.popTimed c.queue s.queue).1.1 := by
  cases h : (WorkQueue.popTimed c.queue s.queue).1.1 <;> simp [stepTimed, h]

theorem stepTimed_progress {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (pred : IndexedAdjacency.Rows n) (hp : Bounded pred) (s : State n) (j : Fin n)
    (h : (stepTimed c owner player pred hp s).1.1 = some j) :
    WorkQueue.done (stepTimed c owner player pred hp s).1.2.queue = WorkQueue.done s.queue ++ [j] ∧
      j ∉ WorkQueue.done s.queue ∧
      (stepTimed c owner player pred hp s).1.2.queue.cursor = s.queue.cursor + 1 := by
  rw [stepTimed_tag] at h
  have hw := WorkQueue.popTimed_some c.queue s.queue j h
  simpa only [stepTimed, h, rowTimed_done, rowTimed_cursor] using hw

theorem stepTimed_invariant {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (out pred : IndexedAdjacency.Rows n) (hp : Bounded pred)
    (hm : ∀ i j : Fin n, (IndexedAdjacency.read pred j).count i.val =
      (IndexedAdjacency.read out i).count j.val) (s : State n) (hs : Invariant out s) :
    Invariant out (stepTimed c owner player pred hp s).1.2 := by
  cases h : (WorkQueue.popTimed c.queue s.queue).1.1 with
  | none =>
      have hq := WorkQueue.popTimed_none_queue c.queue s.queue h
      simpa only [stepTimed, h, hq] using hs
  | some j =>
      have hw := WorkQueue.popTimed_some c.queue s.queue j h
      have hf : j.val ∉ (WorkQueue.done s.queue).map Fin.val := by
        intro hin
        obtain ⟨i, hi, he⟩ := List.mem_map.mp hin
        exact hw.2.1 (Fin.ext he ▸ hi)
      intro i
      simp only [stepTimed, h, rowTimed_degree, rowTimed_done]
      rw [hs i, hm i j, hw.1, List.map_append, List.map_cons, List.map_nil]
      have hr := remaining_cons (IndexedAdjacency.read out i)
        ((WorkQueue.done s.queue).map Fin.val) j.val hf
      have he := remaining_perm (IndexedAdjacency.read out i)
        (((WorkQueue.done s.queue).map Fin.val) ++ [j.val])
        (j.val :: (WorkQueue.done s.queue).map Fin.val) (by intro k; simp [or_comm])
      omega

theorem invariant_zero_iff {n : Nat} (out : IndexedAdjacency.Rows n) (s : State n)
    (hs : Invariant out s) (i : Fin n) :
    degree s.counts i = 0 ↔
      ∀ j ∈ IndexedAdjacency.read out i, j ∈ (WorkQueue.done s.queue).map Fin.val := by
  rw [hs i, remaining_zero_iff]

def remainingWork {n : Nat} (pred : IndexedAdjacency.Rows n) (s : State n) : Nat :=
  ∑ i : Fin n, if i ∈ WorkQueue.done s.queue then 0 else (IndexedAdjacency.read pred i).length

theorem remainingWork_le {n : Nat} (pred : IndexedAdjacency.Rows n) (s : State n) :
    remainingWork pred s ≤ IndexedRowMass.mass pred := by
  have he : ∀ i : Fin n,
      (if i ∈ WorkQueue.done s.queue then 0 else (IndexedAdjacency.read pred i).length) +
      (if i ∈ WorkQueue.done s.queue then (IndexedAdjacency.read pred i).length else 0) =
      (IndexedAdjacency.read pred i).length := by
    intro i
    by_cases h : i ∈ WorkQueue.done s.queue <;> simp [h]
  have hs := congrArg (fun f : Fin n → Nat => ∑ i, f i) (funext he)
  have hsum : remainingWork pred s +
      (∑ i : Fin n, if i ∈ WorkQueue.done s.queue then (IndexedAdjacency.read pred i).length else 0) =
      IndexedRowMass.mass pred := by
    simpa only [Finset.sum_add_distrib, remainingWork, IndexedRowMass.mass] using hs
  omega

theorem remainingWork_step {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (pred : IndexedAdjacency.Rows n) (hp : Bounded pred) (s : State n) (j : Fin n)
    (h : (stepTimed c owner player pred hp s).1.1 = some j) :
    remainingWork pred (stepTimed c owner player pred hp s).1.2 +
      (IndexedAdjacency.read pred j).length = remainingWork pred s := by
  have hw := stepTimed_progress c owner player pred hp s j h
  have he : ∀ i : Fin n,
      (if i ∈ WorkQueue.done (stepTimed c owner player pred hp s).1.2.queue then 0
        else (IndexedAdjacency.read pred i).length) +
      (if i = j then (IndexedAdjacency.read pred i).length else 0) =
      (if i ∈ WorkQueue.done s.queue then 0 else (IndexedAdjacency.read pred i).length) := by
    intro i
    rw [hw.1]
    by_cases hij : i = j
    · subst i; simp [hw.2.1]
    · by_cases hi : i ∈ WorkQueue.done s.queue <;> simp [hij, hi]
  have hs := congrArg (fun f : Fin n → Nat => ∑ i, f i) (funext he)
  simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    remainingWork] using hs

theorem stepTimed_cost_some {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (pred : IndexedAdjacency.Rows n) (hp : Bounded pred) (s : State n) (j : Fin n)
    (h : (WorkQueue.popTimed c.queue s.queue).1.1 = some j) :
    (stepTimed c owner player pred hp s).2 ≤ WorkQueue.popUnit c.queue + c.rowRead + 3 +
      arcUnit c * (IndexedAdjacency.read pred j).length := by
  have hr := rowTimed_cost c owner player
    (⟨(WorkQueue.popTimed c.queue s.queue).1.2, s.counts⟩ : State n)
    (IndexedAdjacency.read pred j) (hp j)
  have hq := WorkQueue.popTimed_cost c.queue s.queue
  simp only [stepTimed, h]
  omega

def runTimed {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (pred : IndexedAdjacency.Rows n) (hp : Bounded pred) : Nat → State n → State n × Nat
  | 0, s => (s, 1)
  | fuel + 1, s =>
      let r := stepTimed c owner player pred hp s
      match r.1.1 with
      | none => (r.1.2, r.2 + 1)
      | some _ =>
          let t := runTimed c owner player pred hp fuel r.1.2
          (t.1, r.2 + t.2 + 2)

theorem runTimed_invariant {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (out pred : IndexedAdjacency.Rows n) (hp : Bounded pred)
    (hm : ∀ i j : Fin n, (IndexedAdjacency.read pred j).count i.val =
      (IndexedAdjacency.read out i).count j.val) (fuel : Nat) (s : State n)
    (hs : Invariant out s) : Invariant out (runTimed c owner player pred hp fuel s).1 := by
  induction fuel generalizing s with
  | zero => exact hs
  | succ fuel ih =>
      have ht := stepTimed_invariant c owner player out pred hp hm s hs
      cases h : (stepTimed c owner player pred hp s).1.1
      · simpa only [runTimed, h] using ht
      · simpa only [runTimed, h] using ih _ ht

theorem runTimed_exhausted {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (pred : IndexedAdjacency.Rows n) (hp : Bounded pred) (fuel : Nat) (s : State n)
    (hf : n ≤ s.queue.cursor + fuel) :
    (runTimed c owner player pred hp fuel s).1.queue.cursor =
      (runTimed c owner player pred hp fuel s).1.queue.items.size := by
  induction fuel generalizing s with
  | zero =>
      have hc := s.queue.cursor_le
      have hn := WorkQueue.size_le s.queue
      change s.queue.cursor = s.queue.items.size
      omega
  | succ fuel ih =>
      cases h : (stepTimed c owner player pred hp s).1.1 with
      | none =>
          have hpop : (WorkQueue.popTimed c.queue s.queue).1.1 = none := by
            simpa only [stepTimed_tag] using h
          have hq := WorkQueue.popTimed_none_queue c.queue s.queue hpop
          have hc := (WorkQueue.popTimed_none_iff c.queue s.queue).mp hpop
          simpa only [runTimed, h, stepTimed, hpop, hq] using hc
      | some j =>
          have hc := (stepTimed_progress c owner player pred hp s j h).2.2
          simpa only [runTimed, h] using ih (stepTimed c owner player pred hp s).1.2 (by omega)

def vertexUnit (c : Prices) : Nat := WorkQueue.popUnit c.queue + c.rowRead + 5

theorem runTimed_cost_remaining {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (pred : IndexedAdjacency.Rows n) (hp : Bounded pred) (fuel : Nat) (s : State n) :
    (runTimed c owner player pred hp fuel s).2 ≤ WorkQueue.popUnit c.queue + 2 +
      vertexUnit c * (n - s.queue.cursor) + arcUnit c * remainingWork pred s := by
  induction fuel generalizing s with
  | zero => change 1 ≤ _; omega
  | succ fuel ih =>
      cases h : (stepTimed c owner player pred hp s).1.1 with
      | none =>
          have hpop : (WorkQueue.popTimed c.queue s.queue).1.1 = none := by
            simpa only [stepTimed_tag] using h
          have hq := WorkQueue.popTimed_cost c.queue s.queue
          simp only [runTimed, h, stepTimed, hpop]
          omega
      | some j =>
          let t := (stepTimed c owner player pred hp s).1.2
          have ht := ih t
          have hpop : (WorkQueue.popTimed c.queue s.queue).1.1 = some j := by
            simpa only [stepTimed_tag] using h
          have hc := stepTimed_cost_some c owner player pred hp s j hpop
          have hw := remainingWork_step c owner player pred hp s j h
          have hcur := (stepTimed_progress c owner player pred hp s j h).2.2
          have hbound := WorkQueue.cursor_le t.queue
          have hdiff : n - s.queue.cursor = (n - t.queue.cursor) + 1 := by
            change t.queue.cursor = s.queue.cursor + 1 at hcur
            omega
          have hweight := congrArg (fun x => arcUnit c * x) hw
          simp only [runTimed, h]
          change (stepTimed c owner player pred hp s).2 +
            (runTimed c owner player pred hp fuel t).2 + 2 ≤ _
          rw [hdiff]
          simp only [vertexUnit, Nat.mul_add, Nat.mul_one] at *
          nlinarith

theorem runTimed_cost {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (pred : IndexedAdjacency.Rows n) (hp : Bounded pred) (fuel : Nat) (s : State n) :
    (runTimed c owner player pred hp fuel s).2 ≤ WorkQueue.popUnit c.queue + 2 +
      vertexUnit c * n + arcUnit c * IndexedRowMass.mass pred := by
  have h := runTimed_cost_remaining c owner player pred hp fuel s
  have hv := Nat.mul_le_mul_left (vertexUnit c) (Nat.sub_le n s.queue.cursor)
  have he := Nat.mul_le_mul_left (arcUnit c) (remainingWork_le pred s)
  omega

end Path2.CounterPropagation
