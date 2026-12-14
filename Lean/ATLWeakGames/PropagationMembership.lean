import ATLWeakGames.CounterPropagation

/-!
# Queue membership and predecessor updates

The propagation loop preserves the relation between the processed vertices, the queue marks
and the changes to residual counters.
-/
namespace ATLWeakGames.PropagationMembership

open CounterPropagation
open IndexedSolverData (degree Bounded)

def edge {n : Nat} (out : IndexedAdjacency.Rows n) (i j : Fin n) : Prop :=
  j.val ∈ IndexedAdjacency.read out i

theorem mem_take_imp_mem {X : Type} (xs : List X) (k : Nat) (x : X) :
    x ∈ xs.take k → x ∈ xs := by
  induction k generalizing xs with
  | zero => simp
  | succ k ih =>
      cases xs with
      | nil => simp
      | cons y ys =>
          change x ∈ y :: ys.take k → x ∈ y :: ys
          intro h
          rcases List.mem_cons.mp h with he | ht
          · exact List.mem_cons.mpr (Or.inl he)
          · exact List.mem_cons.mpr (Or.inr (ih ys ht))

theorem done_mem {n : Nat} (q : WorkQueue.Queue n) (i : Fin n)
    (h : i ∈ WorkQueue.done q) : i ∈ q.items.toList :=
  mem_take_imp_mem q.items.toList q.cursor i h

theorem done_eq_items {n : Nat} (q : WorkQueue.Queue n)
    (h : q.cursor = q.items.size) : WorkQueue.done q = q.items.toList := by
  have hl : q.cursor = q.items.toList.length := by simpa using h
  simp only [WorkQueue.done, hl, List.take_length]

theorem popTimed_items {n : Nat} (c : WorkQueue.Prices) (q : WorkQueue.Queue n) :
    (WorkQueue.popTimed c q).1.2.items = q.items := by
  unfold WorkQueue.popTimed
  split <;> rfl

theorem popTimed_mem {n : Nat} (c : WorkQueue.Prices) (q : WorkQueue.Queue n)
    (j : Fin n) (h : (WorkQueue.popTimed c q).1.1 = some j) : j ∈ q.items.toList := by
  unfold WorkQueue.popTimed at h
  split at h
  · rename_i hk
    have he : q.items[q.cursor] = j := Option.some.inj h
    have ht : q.cursor < q.items.toList.length := by simpa using hk
    simpa [he] using (List.getElem_mem ht : q.items.toList[q.cursor] ∈ q.items.toList)
  · simp at h

theorem transpose_edge {n : Nat} (out pred : IndexedAdjacency.Rows n)
    (hm : ∀ i j : Fin n, (IndexedAdjacency.read pred j).count i.val =
      (IndexedAdjacency.read out i).count j.val) (i j : Fin n) :
    i.val ∈ IndexedAdjacency.read pred j ↔ edge out i j := by
  unfold edge
  rw [← List.count_pos_iff, hm, List.count_pos_iff]

theorem rowTimed_mem {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (s : State n) (xs : List Nat) (h : ∀ j ∈ xs, j < n) (i : Fin n) :
    i ∈ (rowTimed c owner player s xs h).1.queue.items.toList ↔
      i ∈ s.queue.items.toList ∨
        (i.val ∈ xs ∧ (owner i = player ∨ degree s.counts i ≤ xs.count i.val)) := by
  induction xs generalizing s with
  | nil => simp [rowTimed]
  | cons j xs ih =>
      let k : Fin n := ⟨j, h j (by simp)⟩
      change i ∈ (rowTimed c owner player (visitTimed c owner player s k).1 xs
        _).1.queue.items.toList ↔ _
      rw [ih, visitTimed_mem, visitTimed_counts, RemainingCounters.decrement_read]
      by_cases he : k = i
      · have hv : j = i.val := congrArg Fin.val he
        simp only [he, hv, List.mem_cons, List.count_cons_self,
          true_or, true_and]
        have hm : i.val ∈ xs ↔ 0 < xs.count i.val := List.count_pos_iff.symm
        rw [hm]
        have har : (degree s.counts i ≤ 1 ∨
            (0 < xs.count i.val ∧ degree s.counts i - 1 ≤ xs.count i.val)) ↔
            degree s.counts i ≤ xs.count i.val + 1 := by omega
        by_cases ho : owner i = player
        · simp [ho]
        · simpa [ho, or_assoc] using
            (or_congr (Iff.rfl : (i ∈ s.queue.items.toList) ↔ i ∈ s.queue.items.toList) har)
      · have hv : j ≠ i.val := fun hval => he (Fin.ext hval)
        simp only [if_neg he, Ne.symm he, false_and, or_false]
        simp [List.mem_cons, hv, Ne.symm hv]

theorem stepTimed_none {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (pred : IndexedAdjacency.Rows n) (hp : Bounded pred) (s : State n)
    (h : (WorkQueue.popTimed c.queue s.queue).1.1 = none) :
    (stepTimed c owner player pred hp s).1.2 = s := by
  have hq := WorkQueue.popTimed_none_queue c.queue s.queue h
  simp only [stepTimed, h, hq]

theorem stepTimed_mem_some {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (pred : IndexedAdjacency.Rows n) (hp : Bounded pred) (s : State n) (j : Fin n)
    (h : (WorkQueue.popTimed c.queue s.queue).1.1 = some j) (i : Fin n) :
    i ∈ (stepTimed c owner player pred hp s).1.2.queue.items.toList ↔
      i ∈ s.queue.items.toList ∨
        (i.val ∈ IndexedAdjacency.read pred j ∧
          (owner i = player ∨ degree s.counts i ≤ (IndexedAdjacency.read pred j).count i.val)) := by
  simp only [stepTimed, h, rowTimed_mem, popTimed_items]

theorem stepTimed_degree_some {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (pred : IndexedAdjacency.Rows n) (hp : Bounded pred) (s : State n) (j : Fin n)
    (h : (WorkQueue.popTimed c.queue s.queue).1.1 = some j) (i : Fin n) :
    degree (stepTimed c owner player pred hp s).1.2.counts i =
      degree s.counts i - (IndexedAdjacency.read pred j).count i.val := by
  simp only [stepTimed, h, rowTimed_degree]

theorem stepTimed_mono {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (pred : IndexedAdjacency.Rows n) (hp : Bounded pred) (s : State n) (i : Fin n)
    (hi : i ∈ s.queue.items.toList) :
    i ∈ (stepTimed c owner player pred hp s).1.2.queue.items.toList := by
  cases h : (WorkQueue.popTimed c.queue s.queue).1.1 with
  | none => simpa only [stepTimed_none c owner player pred hp s h] using hi
  | some j => exact (stepTimed_mem_some c owner player pred hp s j h i).mpr (Or.inl hi)

theorem runTimed_mono {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (pred : IndexedAdjacency.Rows n) (hp : Bounded pred) (fuel : Nat) (s : State n) (i : Fin n)
    (hi : i ∈ s.queue.items.toList) :
    i ∈ (runTimed c owner player pred hp fuel s).1.queue.items.toList := by
  induction fuel generalizing s with
  | zero => exact hi
  | succ fuel ih =>
      have ht := stepTimed_mono c owner player pred hp s i hi
      cases h : (stepTimed c owner player pred hp s).1.1
      · simpa only [runTimed, h] using ht
      · simpa only [runTimed, h] using ih _ ht

theorem invariant_zero_fin {n : Nat} (out : IndexedAdjacency.Rows n) (s : State n)
    (hs : Invariant out s) (i : Fin n) (hz : degree s.counts i = 0)
    (j : Fin n) (hj : edge out i j) : j ∈ WorkQueue.done s.queue := by
  have hm := (invariant_zero_iff out s hs i).mp hz j.val hj
  obtain ⟨k, hk, he⟩ := List.mem_map.mp hm
  exact Fin.ext he ▸ hk

theorem invariant_zero_of_fin {n : Nat} (out : IndexedAdjacency.Rows n) (hb : Bounded out)
    (s : State n) (hs : Invariant out s) (i : Fin n)
    (hall : ∀ j : Fin n, edge out i j → j ∈ WorkQueue.done s.queue) : degree s.counts i = 0 := by
  apply (invariant_zero_iff out s hs i).mpr
  intro j hj
  let k : Fin n := ⟨j, hb i j hj⟩
  exact List.mem_map.mpr ⟨k, hall k hj, rfl⟩

end ATLWeakGames.PropagationMembership
