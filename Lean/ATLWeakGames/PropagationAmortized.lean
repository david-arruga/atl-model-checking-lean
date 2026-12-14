import ATLWeakGames.PropagationMembership

/-!
# Amortized work across phases

A potential accounts for processed vertices and predecessor occurrences. Its decreases
telescope across successive phases, avoiding a separate graph-size charge for each priority.
-/
namespace ATLWeakGames.PropagationAmortized

open CounterPropagation PropagationMembership
open IndexedSolverData (Bounded)

def potential {n : Nat} (c : Prices) (pred : IndexedAdjacency.Rows n) (s : State n) : Nat :=
  vertexUnit c * (n - s.queue.cursor) + arcUnit c * remainingWork pred s

theorem potential_le {n : Nat} (c : Prices) (pred : IndexedAdjacency.Rows n) (s : State n) :
    potential c pred s ≤ vertexUnit c * n + arcUnit c * IndexedRowMass.mass pred := by
  have hv := Nat.mul_le_mul_left (vertexUnit c) (Nat.sub_le n s.queue.cursor)
  have he := Nat.mul_le_mul_left (arcUnit c) (remainingWork_le pred s)
  unfold potential
  omega

theorem stepTimed_potential {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (pred : IndexedAdjacency.Rows n) (hp : Bounded pred) (s : State n) (j : Fin n)
    (h : (stepTimed c owner player pred hp s).1.1 = some j) :
    (stepTimed c owner player pred hp s).2 + 2 +
      potential c pred (stepTimed c owner player pred hp s).1.2 ≤ potential c pred s := by
  let t := (stepTimed c owner player pred hp s).1.2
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
  change _ + 2 + potential c pred t ≤ _
  unfold potential
  rw [hdiff]
  simp only [vertexUnit, Nat.mul_add, Nat.mul_one] at *
  nlinarith

/-- The drop in potential pays for propagation up to a fixed overhead per call. -/
theorem runTimed_potential {n : Nat} (c : Prices) (owner : Fin n → Bool) (player : Bool)
    (pred : IndexedAdjacency.Rows n) (hp : Bounded pred) (fuel : Nat) (s : State n) :
    (runTimed c owner player pred hp fuel s).2 +
      potential c pred (runTimed c owner player pred hp fuel s).1 ≤
      WorkQueue.popUnit c.queue + 2 + potential c pred s := by
  induction fuel generalizing s with
  | zero => change 1 + potential c pred s ≤ _; omega
  | succ fuel ih =>
      cases h : (stepTimed c owner player pred hp s).1.1 with
      | none =>
          have hpop : (WorkQueue.popTimed c.queue s.queue).1.1 = none := by
            simpa only [stepTimed_tag] using h
          have hq := WorkQueue.popTimed_cost c.queue s.queue
          have he := stepTimed_none c owner player pred hp s hpop
          simp only [runTimed, h, he]
          have hc : (stepTimed c owner player pred hp s).2 ≤ WorkQueue.popUnit c.queue + 1 := by
            simpa only [stepTimed, hpop] using Nat.add_le_add_right hq 1
          omega
      | some j =>
          have ht := ih (stepTimed c owner player pred hp s).1.2
          have hs := stepTimed_potential c owner player pred hp s j h
          simp only [runTimed, h]
          omega

end ATLWeakGames.PropagationAmortized
