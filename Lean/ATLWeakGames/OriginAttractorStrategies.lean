import ATLWeakGames.AttractorStrategies
import ATLWeakGames.OriginAttractor

/-!
# Reachability strategies on the constructed arena

Queue membership characterizes the region from which a player can force a visit to a seed.
Winning the weak objective additionally requires the priority argument.
-/
namespace ATLWeakGames.OriginAttractorStrategies

open ATLExecutable ACGFiniteEnumeration AttractorStrategies

variable {P Agt : Type} {n : Nat}
variable (C : CGS P Agt (Fin n)) (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt]
variable {E : Listing C} {letter : Fin n → P → Bool}

theorem follows_accept_iff (b : OriginSolverData.Bundle C p E letter)
    (sigma : Fin b.game.values.graph.vertexCount → Fin b.game.values.graph.vertexCount)
    (rho : Nat → Fin b.game.values.graph.vertexCount) :
    Follows (ConstructedWeakGame.game C p b.game).arena.E
      (OriginPropagation.owner C p b) true sigma rho ↔
      playConsistentAcc (ConstructedWeakGame.game C p b.game).arena sigma rho := Iff.rfl

theorem follows_reject_iff (b : OriginSolverData.Bundle C p E letter)
    (sigma : Fin b.game.values.graph.vertexCount → Fin b.game.values.graph.vertexCount)
    (rho : Nat → Fin b.game.values.graph.vertexCount) :
    Follows (ConstructedWeakGame.game C p b.game).arena.E
      (OriginPropagation.owner C p b) false sigma rho ↔
      playConsistentRej (ConstructedWeakGame.game C p b.game).arena sigma rho := Iff.rfl

theorem mark_iff_forces (c : CounterPropagation.Prices) (player : Bool)
    (b : OriginSolverData.Bundle C p E letter) (seeds : List (Fin b.game.values.graph.vertexCount))
    (i : Fin b.game.values.graph.vertexCount) :
    (SeededPropagation.markedTimed c.queue (OriginAttractor.runTimed C p c
      player b seeds).1.state i).1 = true ↔
      Forces (ConstructedWeakGame.game C p b.game).arena.E
        (OriginPropagation.owner C p b) player seeds i := by
  classical
  exact (OriginAttractor.runTimed_mark_iff C p c player b seeds i).trans
    (region_iff_forces _ _ _ seeds (List.finRange _) (by simp) b.game.total_ok i)

theorem mark_accept_iff (c : CounterPropagation.Prices)
    (b : OriginSolverData.Bundle C p E letter) (seeds : List (Fin b.game.values.graph.vertexCount))
    (i : Fin b.game.values.graph.vertexCount) :
    (SeededPropagation.markedTimed c.queue (OriginAttractor.runTimed C p c true
      b seeds).1.state i).1 = true ↔
      ∃ sigma, validMemorylessStrategy (ConstructedWeakGame.game C p b.game).arena
        (ConstructedWeakGame.game C p b.game).arena.V_acc sigma ∧
        ∀ rho, rho 0 = i → playConsistentAcc (ConstructedWeakGame.game C p b.game).arena sigma rho →
          ∃ k, rho k ∈ seeds :=
  mark_iff_forces C p c true b seeds i

theorem mark_reject_iff (c : CounterPropagation.Prices)
    (b : OriginSolverData.Bundle C p E letter) (seeds : List (Fin b.game.values.graph.vertexCount))
    (i : Fin b.game.values.graph.vertexCount) :
    (SeededPropagation.markedTimed c.queue (OriginAttractor.runTimed C p c
      false b seeds).1.state i).1 = true ↔
      ∃ sigma, validMemorylessStrategy (ConstructedWeakGame.game C p b.game).arena
        (ConstructedWeakGame.game C p b.game).arena.V_rej sigma ∧
        ∀ rho, rho 0 = i → playConsistentRej (ConstructedWeakGame.game C p b.game).arena sigma rho →
          ∃ k, rho k ∈ seeds :=
  mark_iff_forces C p c false b seeds i

theorem uniform_reachability (c : CounterPropagation.Prices) (player : Bool)
    (b : OriginSolverData.Bundle C p E letter) (seeds :
      List (Fin b.game.values.graph.vertexCount)) :
    ∃ sigma : Fin b.game.values.graph.vertexCount → Fin b.game.values.graph.vertexCount,
      (∀ i, (ConstructedWeakGame.game C p b.game).arena.E i (sigma i)) ∧
      ∀ rho, Follows (ConstructedWeakGame.game C p b.game).arena.E
        (OriginPropagation.owner C p b) player sigma rho →
        (SeededPropagation.markedTimed c.queue (OriginAttractor.runTimed C p
          c player b seeds).1.state (rho 0)).1 = true →
        ∃ k, k ≤ AttractorRanks.rank (ConstructedWeakGame.game C p b.game).arena.E
          (OriginPropagation.owner C p b) player seeds (rho 0) ∧ rho k ∈ seeds := by
  classical
  obtain ⟨sigma, hlegal, hreach⟩ := reachability_strategy
    (ConstructedWeakGame.game C p b.game).arena.E (OriginPropagation.owner C p b) player seeds
    (List.finRange _) (by simp) b.game.total_ok
  refine ⟨sigma, hlegal, ?_⟩
  intro rho hf hm
  obtain ⟨k, hk, hs, _⟩ := hreach rho hf ((OriginAttractor.runTimed_mark_iff
    C p c player b seeds _).mp hm)
  exact ⟨k, hk, hs⟩

theorem uniform_avoidance (c : CounterPropagation.Prices) (player : Bool)
    (b : OriginSolverData.Bundle C p E letter) (seeds :
      List (Fin b.game.values.graph.vertexCount)) :
    ∃ tau : Fin b.game.values.graph.vertexCount → Fin b.game.values.graph.vertexCount,
      (∀ i, (ConstructedWeakGame.game C p b.game).arena.E i (tau i)) ∧
      ∀ rho, Follows (ConstructedWeakGame.game C p b.game).arena.E
        (OriginPropagation.owner C p b) (!player) tau rho →
        (SeededPropagation.markedTimed c.queue (OriginAttractor.runTimed C p
          c player b seeds).1.state (rho 0)).1 ≠ true →
        ∀ k, (SeededPropagation.markedTimed c.queue
          (OriginAttractor.runTimed C p c player b seeds).1.state (rho k)).1 ≠ true ∧
            rho k ∉ seeds := by
  obtain ⟨tau, hlegal, havoid⟩ := avoidance_strategy
    (ConstructedWeakGame.game C p b.game).arena.E (OriginPropagation.owner C
      p b) player seeds b.game.total_ok
  refine ⟨tau, hlegal, ?_⟩
  intro rho hf hm k
  have hi : ¬ AttractorClosure.Region (ConstructedWeakGame.game C p b.game).arena.E
      (OriginPropagation.owner C p b) player seeds (rho 0) :=
    fun h => hm ((OriginAttractor.runTimed_mark_iff C p c player b seeds _).mpr h)
  have hk := havoid rho hf hi k
  exact ⟨fun h => hk.1 ((OriginAttractor.runTimed_mark_iff C p c player b seeds _).mp h), hk.2⟩

theorem unmarked_subarena (c : CounterPropagation.Prices) (player : Bool)
    (b : OriginSolverData.Bundle C p E letter) (seeds :
      List (Fin b.game.values.graph.vertexCount)) :
    SubArena (ConstructedWeakGame.game C p b.game).arena
      (fun i => (SeededPropagation.markedTimed c.queue
        (OriginAttractor.runTimed C p c player b seeds).1.state i).1 ≠ true) := by
  intro i hi
  have hn : ¬ AttractorClosure.Region (ConstructedWeakGame.game C p b.game).arena.E
      (OriginPropagation.owner C p b) player seeds i :=
    fun h => hi ((OriginAttractor.runTimed_mark_iff C p c player b seeds i).mpr h)
  obtain ⟨j, he, hj⟩ := outside_total _ _ _ seeds b.game.total_ok i hn
  exact ⟨j, fun h => hj ((OriginAttractor.runTimed_mark_iff C p c player b seeds j).mp h), he⟩

end ATLWeakGames.OriginAttractorStrategies
