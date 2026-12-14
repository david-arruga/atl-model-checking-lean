import ATLWeakGames.LabelledPropagation
import ATLWeakGames.PersistentAttractor

/-!
# Player assignments across phases

A vertex retains the player of the phase that first processed it. This records more
information than the cumulative set of removed vertices.
-/
namespace ATLWeakGames.LabelledAttractor

open LabelledPropagation
open IndexedSolverData (Bounded)

def phaseTimed {n : Nat} (c : CounterPropagation.Prices) (l : IndexedAdjacency.Prices)
    (owner : Fin n → Bool) (player : Bool) (pred : IndexedAdjacency.Rows n) (hp : Bounded pred)
    (s : State n) (seeds : List (Fin n)) : State n × Nat :=
  let q := PersistentAttractor.seedTimed c.queue s.core seeds
  let r := LabelledPropagation.runTimed c l owner player pred hp
    (n - q.1.queue.cursor) ⟨q.1, s.labels⟩
  (r.1, q.2 + r.2 + 1)

theorem phaseTimed_core {n : Nat} (c : CounterPropagation.Prices) (l : IndexedAdjacency.Prices)
    (owner : Fin n → Bool) (player : Bool) (pred : IndexedAdjacency.Rows n) (hp : Bounded pred)
    (s : State n) (seeds : List (Fin n)) :
    (phaseTimed c l owner player pred hp s seeds).1.core =
      (PersistentAttractor.phaseTimed c owner player pred hp s.core seeds).1 := by
  simp only [phaseTimed, LabelledPropagation.runTimed_core, PersistentAttractor.phaseTimed]

theorem phaseTimed_exhausted {n : Nat} (c : CounterPropagation.Prices) (l : IndexedAdjacency.Prices)
    (owner : Fin n → Bool) (player : Bool) (pred : IndexedAdjacency.Rows n) (hp : Bounded pred)
    (s : State n) (seeds : List (Fin n)) :
    (phaseTimed c l owner player pred hp s seeds).1.core.queue.cursor =
      (phaseTimed c l owner player pred hp s seeds).1.core.queue.items.size := by
  simp only [phaseTimed_core]
  exact PersistentAttractor.phaseTimed_exhausted c owner player pred hp s.core seeds

theorem phaseTimed_cursor_mono {n : Nat} (c : CounterPropagation.Prices) (l :
    IndexedAdjacency.Prices)
    (owner : Fin n → Bool) (player : Bool) (pred : IndexedAdjacency.Rows n) (hp : Bounded pred)
    (s : State n) (seeds : List (Fin n)) :
    s.core.queue.cursor ≤ (phaseTimed c l owner player pred hp s seeds).1.core.queue.cursor := by
  have h := coreRun_cursor_mono c owner player pred hp
    (n - (PersistentAttractor.seedTimed c.queue s.core seeds).1.queue.cursor)
    (PersistentAttractor.seedTimed c.queue s.core seeds).1
  simpa only [phaseTimed, LabelledPropagation.runTimed_core, PersistentAttractor.seedTimed,
    SeededPropagation.seedTimed_cursor] using h

theorem phaseTimed_assigned {n : Nat} (c : CounterPropagation.Prices) (l : IndexedAdjacency.Prices)
    (owner : Fin n → Bool) (player : Bool) (pred : IndexedAdjacency.Rows n) (hp : Bounded pred)
    (s : State n) (hs : Assigned s) (seeds : List (Fin n)) :
    Assigned (phaseTimed c l owner player pred hp s seeds).1 := by
  apply LabelledPropagation.runTimed_assigned
  intro i
  simpa only [PersistentAttractor.seedTimed, SeededPropagation.seedTimed_done] using hs i

theorem phaseTimed_cost_difference {n : Nat} (c : CounterPropagation.Prices) (l :
    IndexedAdjacency.Prices)
    (owner : Fin n → Bool) (player : Bool) (pred : IndexedAdjacency.Rows n) (hp : Bounded pred)
    (s : State n) (seeds : List (Fin n)) :
    (phaseTimed c l owner player pred hp s seeds).2 =
      (PersistentAttractor.phaseTimed c owner player pred hp s.core seeds).2 + writeUnit l *
        ((phaseTimed c l owner player pred hp s seeds).1.core.queue.cursor -
          s.core.queue.cursor) := by
  have h := LabelledPropagation.runTimed_cost_difference c l owner player pred hp
    (n - (PersistentAttractor.seedTimed c.queue s.core seeds).1.queue.cursor)
    (⟨(PersistentAttractor.seedTimed c.queue s.core seeds).1, s.labels⟩ : State n)
  simp only [LabelledPropagation.runTimed_core, PersistentAttractor.seedTimed,
    SeededPropagation.seedTimed_cursor] at h
  simp only [phaseTimed, PersistentAttractor.phaseTimed, LabelledPropagation.runTimed_core,
    PersistentAttractor.seedTimed, SeededPropagation.seedTimed_cursor]
  omega

theorem phaseTimed_old_read {n : Nat} (c : CounterPropagation.Prices) (l : IndexedAdjacency.Prices)
    (owner : Fin n → Bool) (player : Bool) (pred : IndexedAdjacency.Rows n) (hp : Bounded pred)
    (s : State n) (he : s.core.queue.cursor = s.core.queue.items.size)
    (seeds : List (Fin n)) (i : Fin n) (hi : i ∈ s.core.queue.items.toList) :
    PhaseLabels.read (phaseTimed c l owner player pred hp s seeds).1.labels i =
      PhaseLabels.read s.labels i := by
  apply LabelledPropagation.runTimed_old_read
  simpa only [PersistentAttractor.seedTimed, SeededPropagation.seedTimed_done,
    PropagationMembership.done_eq_items s.core.queue he] using hi

theorem phaseTimed_new_read {n : Nat} (c : CounterPropagation.Prices) (l : IndexedAdjacency.Prices)
    (owner : Fin n → Bool) (player : Bool) (pred : IndexedAdjacency.Rows n) (hp : Bounded pred)
    (s : State n) (he : s.core.queue.cursor = s.core.queue.items.size)
    (seeds : List (Fin n)) (i : Fin n)
    (hi : i ∈ (phaseTimed c l owner player pred hp s seeds).1.core.queue.items.toList)
    (hn : i ∉ s.core.queue.items.toList) :
    PhaseLabels.read (phaseTimed c l owner player pred hp s seeds).1.labels i = some player := by
  apply LabelledPropagation.runTimed_new_read
  · change i ∈ WorkQueue.done (phaseTimed c l owner player pred hp s seeds).1.core.queue
    rw [PropagationMembership.done_eq_items _ (phaseTimed_exhausted c l owner
      player pred hp s seeds)]
    exact hi
  · simpa only [PersistentAttractor.seedTimed, SeededPropagation.seedTimed_done,
      PropagationMembership.done_eq_items s.core.queue he] using hn

theorem phaseTimed_relative_label {n : Nat} (c : CounterPropagation.Prices) (l :
    IndexedAdjacency.Prices)
    (owner : Fin n → Bool) (player : Bool) (out pred : IndexedAdjacency.Rows n)
    (hb : Bounded out) (hp : Bounded pred)
    (hm : ∀ i j : Fin n, (IndexedAdjacency.read pred j).count i.val =
      (IndexedAdjacency.read out i).count j.val)
    (s : State n) (hs : PersistentAttractor.Boundary out s.core) (ha : Assigned s)
    (seeds : List (Fin n)) (i : Fin n) (hi : PersistentAttractor.active s.core i) (w : Bool) :
    PhaseLabels.read (phaseTimed c l owner player pred hp s seeds).1.labels i = some w ↔
      w = player ∧ RelativeAttractor.Region (PropagationMembership.edge out) owner player
        (PersistentAttractor.active s.core) seeds i := by
  have hre := PersistentAttractor.phaseTimed_relative_iff c owner player out
    pred hb hp hm s.core hs seeds i
  constructor
  · intro hw
    have hdone := (phaseTimed_assigned c l owner player pred hp s ha seeds i).mp ⟨w, hw⟩
    rw [PropagationMembership.done_eq_items _ (phaseTimed_exhausted c l owner
      player pred hp s seeds)] at hdone
    have hl := phaseTimed_new_read c l owner player pred hp s hs.2.1 seeds i hdone hi
    have hp' : w = player := Option.some.inj (hw.symm.trans hl)
    rw [phaseTimed_core] at hdone
    exact ⟨hp', hre.mp ⟨hi, hdone⟩⟩
  · rintro ⟨hw, hr⟩
    rw [hw]
    apply phaseTimed_new_read c l owner player pred hp s hs.2.1 seeds i
    · rw [phaseTimed_core]
      exact (hre.mpr hr).2
    · exact hi

def phasesTimed {n : Nat} (c : CounterPropagation.Prices) (l : IndexedAdjacency.Prices)
    (owner : Fin n → Bool) (pred : IndexedAdjacency.Rows n) (hp : Bounded pred) :
    List (Bool × List (Fin n)) → State n → State n × Nat
  | [], s => (s, 1)
  | q :: qs, s =>
      let r := phaseTimed c l owner q.1 pred hp s q.2
      let t := phasesTimed c l owner pred hp qs r.1
      (t.1, r.2 + t.2 + 3)

theorem phasesTimed_core {n : Nat} (c : CounterPropagation.Prices) (l : IndexedAdjacency.Prices)
    (owner : Fin n → Bool) (pred : IndexedAdjacency.Rows n) (hp : Bounded pred)
    (qs : List (Bool × List (Fin n))) (s : State n) :
    (phasesTimed c l owner pred hp qs s).1.core =
      (PersistentAttractor.phasesTimed c owner pred hp qs s.core).1 := by
  induction qs generalizing s with
  | nil => rfl
  | cons q qs ih => simp only [phasesTimed, PersistentAttractor.phasesTimed, ih, phaseTimed_core]

theorem phasesTimed_cursor_mono {n : Nat} (c : CounterPropagation.Prices) (l :
    IndexedAdjacency.Prices)
    (owner : Fin n → Bool) (pred : IndexedAdjacency.Rows n) (hp : Bounded pred)
    (qs : List (Bool × List (Fin n))) (s : State n) :
    s.core.queue.cursor ≤ (phasesTimed c l owner pred hp qs s).1.core.queue.cursor := by
  induction qs generalizing s with
  | nil => exact Nat.le_refl _
  | cons q qs ih =>
      exact (phaseTimed_cursor_mono c l owner q.1 pred hp s q.2).trans
        (ih (phaseTimed c l owner q.1 pred hp s q.2).1)

theorem phasesTimed_assigned {n : Nat} (c : CounterPropagation.Prices) (l : IndexedAdjacency.Prices)
    (owner : Fin n → Bool) (pred : IndexedAdjacency.Rows n) (hp : Bounded pred)
    (qs : List (Bool × List (Fin n))) (s : State n) (hs : Assigned s) :
    Assigned (phasesTimed c l owner pred hp qs s).1 := by
  induction qs generalizing s with
  | nil => exact hs
  | cons q qs ih => exact ih _ (phaseTimed_assigned c l owner q.1 pred hp s hs q.2)

theorem phasesTimed_cost_difference {n : Nat} (c : CounterPropagation.Prices) (l :
    IndexedAdjacency.Prices)
    (owner : Fin n → Bool) (pred : IndexedAdjacency.Rows n) (hp : Bounded pred)
    (qs : List (Bool × List (Fin n))) (s : State n) :
    (phasesTimed c l owner pred hp qs s).2 =
      (PersistentAttractor.phasesTimed c owner pred hp qs s.core).2 + writeUnit l *
        ((phasesTimed c l owner pred hp qs s).1.core.queue.cursor - s.core.queue.cursor) := by
  induction qs generalizing s with
  | nil => simp [phasesTimed, PersistentAttractor.phasesTimed]
  | cons q qs ih =>
      let mid := (phaseTimed c l owner q.1 pred hp s q.2).1
      let finalState := (phasesTimed c l owner pred hp qs mid).1
      have hp' := phaseTimed_cost_difference c l owner q.1 pred hp s q.2
      have ht := ih mid
      have hm := phaseTimed_cursor_mono c l owner q.1 pred hp s q.2
      have hf := phasesTimed_cursor_mono c l owner pred hp qs mid
      have he : finalState.core.queue.cursor - s.core.queue.cursor =
          (mid.core.queue.cursor - s.core.queue.cursor) + (finalState.core.queue.cursor
            - mid.core.queue.cursor) := by
        change s.core.queue.cursor ≤ mid.core.queue.cursor at hm
        change mid.core.queue.cursor ≤ finalState.core.queue.cursor at hf
        omega
      have hw := congrArg (fun k => writeUnit l * k) he
      simp only [Nat.mul_add] at hw
      simp only [phasesTimed, PersistentAttractor.phasesTimed]
      rw [← phaseTimed_core c l owner q.1 pred hp s q.2]
      change (phaseTimed c l owner q.1 pred hp s q.2).2 +
        (phasesTimed c l owner pred hp qs mid).2 + 3 =
        (PersistentAttractor.phaseTimed c owner q.1 pred hp s.core q.2).2 +
        (PersistentAttractor.phasesTimed c owner pred hp qs mid.core).2 + 3 +
        writeUnit l * (finalState.core.queue.cursor - s.core.queue.cursor)
      simp only [mid, finalState] at *
      omega

theorem phasesTimed_old_read {n : Nat} (c : CounterPropagation.Prices) (l : IndexedAdjacency.Prices)
    (owner : Fin n → Bool) (pred : IndexedAdjacency.Rows n) (hp : Bounded pred)
    (qs : List (Bool × List (Fin n))) (s : State n)
    (he : s.core.queue.cursor = s.core.queue.items.size) (i : Fin n) (hi :
      i ∈ s.core.queue.items.toList) :
    PhaseLabels.read (phasesTimed c l owner pred hp qs s).1.labels i =
      PhaseLabels.read s.labels i := by
  induction qs generalizing s with
  | nil => rfl
  | cons q qs ih =>
      have hm : i ∈ (phaseTimed c l owner q.1 pred hp s q.2).1.core.queue.items.toList := by
        rw [phaseTimed_core]
        exact PersistentAttractor.phaseTimed_mono c owner q.1 pred hp s.core q.2 i hi
      have hr := ih (phaseTimed c l owner q.1 pred hp s q.2).1
        (phaseTimed_exhausted c l owner q.1 pred hp s q.2) hm
      simp only [phasesTimed]
      exact hr.trans (phaseTimed_old_read c l owner q.1 pred hp s he q.2 i hi)

end ATLWeakGames.LabelledAttractor
