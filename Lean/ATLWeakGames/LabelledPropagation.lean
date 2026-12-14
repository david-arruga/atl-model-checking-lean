import ATLWeakGames.PhaseLabels
import ATLWeakGames.PropagationMembership

/-!
# Recording the player on dequeue

A vertex receives its label when it is processed. Erasing the labels recovers the underlying
propagation state, and the cursor bounds the number of writes.
-/
namespace ATLWeakGames.LabelledPropagation

open CounterPropagation
open IndexedSolverData (Bounded)

structure State (n : Nat) where
  core : CounterPropagation.State n
  labels : PhaseLabels.Table n

def Assigned {n : Nat} (s : State n) : Prop :=
  ∀ i, (∃ p, PhaseLabels.read s.labels i = some p) ↔ i ∈ WorkQueue.done s.core.queue

def writeUnit (l : IndexedAdjacency.Prices) : Nat := l.write + 3

def runTimed {n : Nat} (c : Prices) (l : IndexedAdjacency.Prices)
    (owner : Fin n → Bool) (player : Bool) (pred : IndexedAdjacency.Rows n) (hp : Bounded pred) :
    Nat → State n → State n × Nat
  | 0, s => (s, 1)
  | fuel + 1, s =>
      let r := CounterPropagation.stepTimed c owner player pred hp s.core
      match r.1.1 with
      | none => (⟨r.1.2, s.labels⟩, r.2 + 1)
      | some j =>
          let t := runTimed c l owner player pred hp fuel
            ⟨r.1.2, PhaseLabels.set s.labels j player⟩
          (t.1, r.2 + t.2 + 2 + writeUnit l)

theorem runTimed_core {n : Nat} (c : Prices) (l : IndexedAdjacency.Prices)
    (owner : Fin n → Bool) (player : Bool) (pred : IndexedAdjacency.Rows n) (hp : Bounded pred)
    (fuel : Nat) (s : State n) :
    (runTimed c l owner player pred hp fuel s).1.core =
      (CounterPropagation.runTimed c owner player pred hp fuel s.core).1 := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
      cases h : (CounterPropagation.stepTimed c owner player pred hp s.core).1.1 <;>
        simp only [runTimed, CounterPropagation.runTimed, h, ih]

theorem coreRun_cursor_mono {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (pred : IndexedAdjacency.Rows n) (hp : Bounded pred) (fuel : Nat) (s :
      CounterPropagation.State n) :
    s.queue.cursor ≤ (CounterPropagation.runTimed c owner player pred hp fuel
      s).1.queue.cursor := by
  induction fuel generalizing s with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
      cases h : (CounterPropagation.stepTimed c owner player pred hp s).1.1 with
      | none =>
          have hpop : (WorkQueue.popTimed c.queue s.queue).1.1 = none := by
            simpa only [CounterPropagation.stepTimed_tag] using h
          simp only [CounterPropagation.runTimed, h,
            PropagationMembership.stepTimed_none c owner player pred hp s hpop]
          exact Nat.le_refl _
      | some j =>
          have ht := ih (CounterPropagation.stepTimed c owner player pred hp s).1.2
          have hc := (CounterPropagation.stepTimed_progress c owner player pred hp s j h).2.2
          simp only [CounterPropagation.runTimed, h]
          omega

theorem runTimed_cost_difference {n : Nat} (c : Prices) (l : IndexedAdjacency.Prices)
    (owner : Fin n → Bool) (player : Bool) (pred : IndexedAdjacency.Rows n) (hp : Bounded pred)
    (fuel : Nat) (s : State n) :
    (runTimed c l owner player pred hp fuel s).2 =
      (CounterPropagation.runTimed c owner player pred hp fuel s.core).2 + writeUnit l *
        ((runTimed c l owner player pred hp fuel s).1.core.queue.cursor - s.core.queue.cursor) := by
  rw [runTimed_core]
  induction fuel generalizing s with
  | zero => simp [runTimed, CounterPropagation.runTimed]
  | succ fuel ih =>
      cases h : (CounterPropagation.stepTimed c owner player pred hp s.core).1.1 with
      | none =>
          have hpop : (WorkQueue.popTimed c.queue s.core.queue).1.1 = none := by
            simpa only [CounterPropagation.stepTimed_tag] using h
          simp only [runTimed, CounterPropagation.runTimed, h,
            PropagationMembership.stepTimed_none c owner player pred hp s.core hpop]
          simp
      | some j =>
          let t : State n := ⟨(CounterPropagation.stepTimed c owner player pred hp s.core).1.2,
            PhaseLabels.set s.labels j player⟩
          have ht := ih t
          have hm := coreRun_cursor_mono c owner player pred hp fuel t.core
          have hc := (CounterPropagation.stepTimed_progress c owner player pred hp s.core j h).2.2
          have he : (CounterPropagation.runTimed c owner player pred hp fuel
            t.core).1.queue.cursor - s.core.queue.cursor =
              ((CounterPropagation.runTimed c owner player pred hp fuel
                t.core).1.queue.cursor - t.core.queue.cursor) + 1 := by
            change t.core.queue.cursor = s.core.queue.cursor + 1 at hc
            omega
          simp only [runTimed, CounterPropagation.runTimed, h]
          change (CounterPropagation.stepTimed c owner player pred hp s.core).2 +
            (runTimed c l owner player pred hp fuel t).2 + 2 + writeUnit l = _
          rw [ht, he, Nat.mul_add, Nat.mul_one]
          simp only [t]
          omega

theorem step_assigned {n : Nat} (s : State n) (hs : Assigned s)
    (next : CounterPropagation.State n) (j : Fin n) (player : Bool)
    (hd : WorkQueue.done next.queue = WorkQueue.done s.core.queue ++ [j]) :
    Assigned (⟨next, PhaseLabels.set s.labels j player⟩ : State n) := by
  intro i
  change (∃ p, PhaseLabels.read (PhaseLabels.set s.labels j player) i = some p) ↔ _
  rw [PhaseLabels.assigned_set, hs i, hd]
  simp [or_comm]

theorem runTimed_assigned {n : Nat} (c : Prices) (l : IndexedAdjacency.Prices)
    (owner : Fin n → Bool) (player : Bool) (pred : IndexedAdjacency.Rows n) (hp : Bounded pred)
    (fuel : Nat) (s : State n) (hs : Assigned s) :
    Assigned (runTimed c l owner player pred hp fuel s).1 := by
  induction fuel generalizing s with
  | zero => exact hs
  | succ fuel ih =>
      cases h : (CounterPropagation.stepTimed c owner player pred hp s.core).1.1 with
      | none =>
          have hpop : (WorkQueue.popTimed c.queue s.core.queue).1.1 = none := by
            simpa only [CounterPropagation.stepTimed_tag] using h
          simpa only [runTimed, h, PropagationMembership.stepTimed_none c owner
            player pred hp s.core hpop] using hs
      | some j =>
          have hd := (CounterPropagation.stepTimed_progress c owner player pred hp s.core j h).1
          simpa only [runTimed, h] using ih _ (step_assigned s hs _ j player hd)

theorem runTimed_old_read {n : Nat} (c : Prices) (l : IndexedAdjacency.Prices)
    (owner : Fin n → Bool) (player : Bool) (pred : IndexedAdjacency.Rows n) (hp : Bounded pred)
    (fuel : Nat) (s : State n) (i : Fin n) (hi : i ∈ WorkQueue.done s.core.queue) :
    PhaseLabels.read (runTimed c l owner player pred hp fuel s).1.labels i =
      PhaseLabels.read s.labels i := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
      cases h : (CounterPropagation.stepTimed c owner player pred hp s.core).1.1 with
      | none => simp only [runTimed, h]
      | some j =>
          have hd := CounterPropagation.stepTimed_progress c owner player pred hp s.core j h
          have hn : j ≠ i := fun he => hd.2.1 (he.symm ▸ hi)
          have hm : i ∈ WorkQueue.done (CounterPropagation.stepTimed c owner
            player pred hp s.core).1.2.queue := by
            rw [hd.1]
            exact List.mem_append.mpr (Or.inl hi)
          simp only [runTimed, h]
          rw [ih _ hm, PhaseLabels.read_set, if_neg hn]

theorem runTimed_new_read {n : Nat} (c : Prices) (l : IndexedAdjacency.Prices)
    (owner : Fin n → Bool) (player : Bool) (pred : IndexedAdjacency.Rows n) (hp : Bounded pred)
    (fuel : Nat) (s : State n) (i : Fin n)
    (hi : i ∈ WorkQueue.done (runTimed c l owner player pred hp fuel s).1.core.queue)
    (hn : i ∉ WorkQueue.done s.core.queue) :
    PhaseLabels.read (runTimed c l owner player pred hp fuel s).1.labels i = some player := by
  induction fuel generalizing s with
  | zero => exact False.elim (hn hi)
  | succ fuel ih =>
      cases h : (CounterPropagation.stepTimed c owner player pred hp s.core).1.1 with
      | none =>
          have hpop : (WorkQueue.popTimed c.queue s.core.queue).1.1 = none := by
            simpa only [CounterPropagation.stepTimed_tag] using h
          have hm : i ∈ WorkQueue.done s.core.queue := by
            simpa only [runTimed, h, PropagationMembership.stepTimed_none c
              owner player pred hp s.core hpop] using hi
          exact False.elim (hn hm)
      | some j =>
          let t : State n := ⟨(CounterPropagation.stepTimed c owner player pred hp s.core).1.2,
            PhaseLabels.set s.labels j player⟩
          have hd := (CounterPropagation.stepTimed_progress c owner player pred hp s.core j h).1
          have hm : i ∈ WorkQueue.done (runTimed c l owner player pred hp fuel t).1.core.queue := by
            simpa only [runTimed, h] using hi
          by_cases he : j = i
          · have hit : i ∈ WorkQueue.done t.core.queue := by
              change i ∈ WorkQueue.done (CounterPropagation.stepTimed c owner
                player pred hp s.core).1.2.queue
              rw [hd]
              simp [he]
            have hr := runTimed_old_read c l owner player pred hp fuel t i hit
            simp only [runTimed, h]
            change PhaseLabels.read (runTimed c l owner player pred hp fuel t).1.labels i = _
            rw [hr]
            simp [t, PhaseLabels.read_set, he]
          · have hnt : i ∉ WorkQueue.done t.core.queue := by
              change i ∉ WorkQueue.done (CounterPropagation.stepTimed c owner
                player pred hp s.core).1.2.queue
              rw [hd]
              simp [hn, Ne.symm he]
            simpa only [runTimed, h] using ih t hm hnt

end ATLWeakGames.LabelledPropagation
