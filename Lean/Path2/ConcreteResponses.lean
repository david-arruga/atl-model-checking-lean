import Path2.ConcreteChoices
import Path2.OriginEdgeTargets

/-! Actual response traversal: retained tuple-cache lookup, actual counted
combination/transition, then the actual prepared state-index lookup.
No supplied semantic transition or move callback is executed. The state-index
bundle and terminals are inputs whose earlier preparation is not charged again.
This is a local consumer refinement, not yet the complete origin constructor.
-/
namespace Path2.ConcreteResponses
open ATLExecutable ACGFiniteEnumeration ACGFiniteMoves ACGFiniteListCost
open CoalitionProfile ConcreteModel ConcreteChoices OriginArena

variable {P : Type} {a n : Nat} (C : CGS P (Fin a) (Fin n))
variable (p : Program P (CoalitionCode (Fin a)))

def lookupPrice (c : PositionDirectory.Prices) : Nat := c.key + c.read + 8
def rowBudget (a : Nat) (c : PositionDirectory.Prices) : Nat :=
  41 + 32 * a + 7 * a * a + lookupPrice c

private theorem traverse_uniform {X Y : Type} (f : X → Y × Nat) (k : Nat)
    (hf : ∀ x, (f x).2 ≤ k) (xs : List X) :
    (traverseTimed f xs).2 ≤ 1 + (k + 3) * xs.length := by
  induction xs with
  | nil => simp [traverseTimed]
  | cons x xs ih =>
      have hh := hf x
      simp only [traverseTimed, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

theorem query_lookup (c : PositionDirectory.Prices) {E : Listing C}
    {letter : Fin n → P → Bool} (b : OriginStateDirectory.Bundle C p E letter)
    (target : ProgramState p) (s : Fin n) :
    b.vertices[(OriginStateDirectory.queryTimed C p c b target s).1.val]? =
      some (.state target s) := (OriginStateDirectory.stateOffset_spec C p b target s).2

def responseTimed (c : PositionDirectory.Prices) {E : Listing C}
    {letter : Fin n → P → Bool} (b : OriginStateDirectory.Bundle C p E letter)
    {M : Type} (ms : List M) (target : ProgramState p)
    (outcome : M → Fin n × Nat) (sink : Nat) : List Nat × Nat :=
  let answers := traverseTimed (fun m =>
    let state := outcome m
    let index := OriginStateDirectory.queryTimed C p c b target state.1
    (index.1.val, state.2 + index.2 + 2)) ms
  let result := appendTimed answers.1 [sink]
  (result.1, answers.2 + result.2 + 3)

theorem responseTimed_decode (c : PositionDirectory.Prices) {E : Listing C}
    {letter : Fin n → P → Bool} (b : OriginStateDirectory.Bundle C p E letter)
    {M : Type} (ms : List M) (target : ProgramState p)
    (outcome : M → Fin n × Nat) (sink : Nat) (v : Vertex C p)
    (hs : b.vertices[sink]? = some v) :
    (responseTimed C p c b ms target outcome sink).1.map (fun j => b.vertices[j]?) =
      (ms.map (fun m => Vertex.state target (outcome m).1) ++ [v]).map some := by
  simp only [responseTimed, appendTimed_value, traverseTimed_value,
    List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
    query_lookup, hs]

theorem responseTimed_length (c : PositionDirectory.Prices) {E : Listing C}
    {letter : Fin n → P → Bool} (b : OriginStateDirectory.Bundle C p E letter)
    {M : Type} (ms : List M) (target : ProgramState p)
    (outcome : M → Fin n × Nat) (sink : Nat) :
    (responseTimed C p c b ms target outcome sink).1.length = ms.length + 1 := by
  simp only [responseTimed, appendTimed_value, traverseTimed_value,
    List.length_append, List.length_map, List.length_cons, List.length_nil]

theorem responseTimed_bound (c : PositionDirectory.Prices) {E : Listing C}
    {letter : Fin n → P → Bool} (b : OriginStateDirectory.Bundle C p E letter)
    {M : Type} (ms : List M) (target : ProgramState p)
    (outcome : M → Fin n × Nat) (sink k : Nat) (hk : ∀ m, (outcome m).2 ≤ k) :
    (responseTimed C p c b ms target outcome sink).2 ≤
      5 + (lookupPrice c + k + 8) * ms.length := by
  have ht := traverse_uniform (fun m =>
    let state := outcome m
    let index := OriginStateDirectory.queryTimed C p c b target state.1
    (index.1.val, state.2 + index.2 + 2)) (k + lookupPrice c + 2)
    (fun m => by
      have hh := hk m
      simp only [OriginStateDirectory.queryTimed_cost, lookupPrice]
      omega) ms
  simp only [responseTimed, appendTimed_cost, traverseTimed_value, List.length_map]
  nlinarith

def remainingTimed {raw : TransitionDirectory.Raw (Fin n) a n}
    (h : TransitionDirectoryCGS.Represents C raw) (model : ConcreteModel.Table raw)
    (c : PositionDirectory.Prices) {E : Listing C} {letter : Fin n → P → Bool}
    (b : OriginStateDirectory.Bundle C p E letter) (t : OriginEdgeTargets.Terminals C p b)
    (s : Fin n) : Choice C p s → List Nat × Nat
  | .box target mask mu =>
      let complement := MaskAdapters.flipTimed mask
      let moves := ConcreteModel.movesTimed C h model s complement.1
      let answer := responseTimed C p c b moves.1 target
        (fun nu => transitionTimed C h model s mask mu nu) t.top
      (answer.1, complement.2 + moves.2 + answer.2 + 3)
  | .diamond target mask nu =>
      let moves := ConcreteModel.movesTimed C h model s mask
      let answer := responseTimed C p c b moves.1 target
        (fun mu => transitionTimed C h model s mask mu nu) t.bot
      (answer.1, moves.2 + answer.2 + 3)

theorem remainingTimed_decode {raw : TransitionDirectory.Raw (Fin n) a n}
    (h : TransitionDirectoryCGS.Represents C raw) (model : ConcreteModel.Table raw)
    (c : PositionDirectory.Prices) {E : Listing C} (he : Aligned C E)
    {letter : Fin n → P → Bool} (b : OriginStateDirectory.Bundle C p E letter)
    (t : OriginEdgeTargets.Terminals C p b) (q : ProgramState p) (s : Fin n)
    (H : Finset (OriginArena.ExecAtom p)) (v : Choice C p s) :
    (remainingTimed C p h model c b t s v).1.map (fun j => b.vertices[j]?) =
      (OriginEdgeTargets.remaining C p E (erase C p q s H v)).map some := by
  cases v with
  | box target mask mu =>
      have hr := responseTimed_decode C p c b
        (ConcreteModel.movesTimed C h model s (MaskAdapters.flip mask)).1 target
        (fun nu => transitionTimed C h model s mask mu nu) t.top .top t.top_ok
      change (responseTimed C p c b
        (ConcreteModel.movesTimed C h model s (MaskAdapters.flip mask)).1 target
        (fun nu => transitionTimed C h model s mask mu nu) t.top).1.map
        (fun j => b.vertices[j]?) = _
      rw [hr]
      simp only [transitionTimed_value, erase, OriginEdgeTargets.remaining]
      rw [← movesTimed_complement C h model E he s mask, List.map_map]
      rfl
  | diamond target mask nu =>
      have hr := responseTimed_decode C p c b
        (ConcreteModel.movesTimed C h model s mask).1 target
        (fun mu => transitionTimed C h model s mask mu nu) t.bot .bot t.bot_ok
      change (responseTimed C p c b
        (ConcreteModel.movesTimed C h model s mask).1 target
        (fun mu => transitionTimed C h model s mask mu nu) t.bot).1.map
        (fun j => b.vertices[j]?) = _
      rw [hr]
      simp only [transitionTimed_value, erase, OriginEdgeTargets.remaining]
      rw [← movesTimed_semantic C h model E he s mask, List.map_map]
      rfl

theorem remainingTimed_length {raw : TransitionDirectory.Raw (Fin n) a n}
    (h : TransitionDirectoryCGS.Represents C raw) (model : ConcreteModel.Table raw)
    (c : PositionDirectory.Prices) {E : Listing C} (he : Aligned C E)
    {letter : Fin n → P → Bool} (b : OriginStateDirectory.Bundle C p E letter)
    (t : OriginEdgeTargets.Terminals C p b) (q : ProgramState p) (s : Fin n)
    (H : Finset (OriginArena.ExecAtom p)) (v : Choice C p s) :
    (remainingTimed C p h model c b t s v).1.length =
      (OriginEdgeTargets.remaining C p E (erase C p q s H v)).length := by
  simpa only [List.length_map] using
    congrArg List.length (remainingTimed_decode C p h model c he b t q s H v)

theorem remainingTimed_bound {raw : TransitionDirectory.Raw (Fin n) a n}
    (h : TransitionDirectoryCGS.Represents C raw) (model : ConcreteModel.Table raw)
    (c : PositionDirectory.Prices) {E : Listing C} {letter : Fin n → P → Bool}
    (b : OriginStateDirectory.Bundle C p E letter) (t : OriginEdgeTargets.Terminals C p b)
    (s : Fin n) (v : Choice C p s) :
    (remainingTimed C p h model c b t s v).2 ≤
      rowBudget a c * (remainingTimed C p h model c b t s v).1.length := by
  have step (r : Nat) :
      21 + 11 * a + (lookupPrice c + (12 + 21 * a + 7 * a * a) + 8) * r ≤
        rowBudget a c * (r + 1) := by
    have hm := Nat.mul_le_mul_right r
      (show lookupPrice c + (12 + 21 * a + 7 * a * a) + 8 ≤ rowBudget a c by
        unfold rowBudget; omega)
    have hc : 21 + 11 * a ≤ rowBudget a c := by unfold rowBudget; omega
    nlinarith
  cases v with
  | box target mask mu =>
      have hr := responseTimed_bound C p c b
        (ConcreteModel.movesTimed C h model s (MaskAdapters.flip mask)).1 target
        (fun nu => transitionTimed C h model s mask mu nu) t.top
        (12 + 21 * a + 7 * a * a) (fun nu => transitionTimed_bound C h model s mask mu nu)
      have hs := step (ConcreteModel.movesTimed C h model s (MaskAdapters.flip mask)).1.length
      have hl := responseTimed_length C p c b
        (ConcreteModel.movesTimed C h model s (MaskAdapters.flip mask)).1 target
        (fun nu => transitionTimed C h model s mask mu nu) t.top
      change (MaskAdapters.flipTimed mask).2 +
        (ConcreteModel.movesTimed C h model s (MaskAdapters.flip mask)).2 +
        (responseTimed C p c b (ConcreteModel.movesTimed C h model s (MaskAdapters.flip mask)).1
          target (fun nu => transitionTimed C h model s mask mu nu) t.top).2 + 3 ≤
        rowBudget a c * (responseTimed C p c b
          (ConcreteModel.movesTimed C h model s (MaskAdapters.flip mask)).1 target
          (fun nu => transitionTimed C h model s mask mu nu) t.top).1.length
      rw [hl, movesTimed_cost, MaskAdapters.flipTimed_cost]
      omega
  | diamond target mask nu =>
      have hr := responseTimed_bound C p c b
        (ConcreteModel.movesTimed C h model s mask).1 target
        (fun mu => transitionTimed C h model s mask mu nu) t.bot
        (12 + 21 * a + 7 * a * a) (fun mu => transitionTimed_bound C h model s mask mu nu)
      have hs := step (ConcreteModel.movesTimed C h model s mask).1.length
      simp only [remainingTimed, responseTimed_length, movesTimed_cost]
      omega

theorem remainingTimed_sound {raw : TransitionDirectory.Raw (Fin n) a n}
    (h : TransitionDirectoryCGS.Represents C raw) (model : ConcreteModel.Table raw)
    (c : PositionDirectory.Prices) {E : Listing C} (he : Aligned C E)
    {letter : Fin n → P → Bool} (b : OriginStateDirectory.Bundle C p E letter)
    (t : OriginEdgeTargets.Terminals C p b) (q : ProgramState p) (s : Fin n)
    (H : Finset (OriginArena.ExecAtom p)) (v : Choice C p s)
    (j : Nat) (hj : j ∈ (remainingTimed C p h model c b t s v).1) :
    ∃ w ∈ OriginEdgeTargets.remaining C p E (erase C p q s H v), b.vertices[j]? = some w := by
  have hm' : b.vertices[j]? ∈
      (remainingTimed C p h model c b t s v).1.map (fun k => b.vertices[k]?) :=
    List.mem_map.mpr ⟨j, hj, rfl⟩
  rw [remainingTimed_decode C p h model c he b t q s H v] at hm'
  obtain ⟨w, hw, hh⟩ := List.mem_map.mp hm'
  exact ⟨w, hw, hh.symm⟩

theorem remainingTimed_complete {raw : TransitionDirectory.Raw (Fin n) a n}
    (h : TransitionDirectoryCGS.Represents C raw) (model : ConcreteModel.Table raw)
    (c : PositionDirectory.Prices) {E : Listing C} (he : Aligned C E)
    {letter : Fin n → P → Bool} (b : OriginStateDirectory.Bundle C p E letter)
    (t : OriginEdgeTargets.Terminals C p b) (q : ProgramState p) (s : Fin n)
    (H : Finset (OriginArena.ExecAtom p)) (v : Choice C p s) (w : Vertex C p)
    (hw : w ∈ OriginEdgeTargets.remaining C p E (erase C p q s H v)) :
    ∃ j ∈ (remainingTimed C p h model c b t s v).1, b.vertices[j]? = some w := by
  have hm : some w ∈ (OriginEdgeTargets.remaining C p E (erase C p q s H v)).map some :=
    List.mem_map.mpr ⟨w, hw, rfl⟩
  rw [← remainingTimed_decode C p h model c he b t q s H v] at hm
  exact List.mem_map.mp hm

theorem remainingTimed_correct_cost {raw : TransitionDirectory.Raw (Fin n) a n}
    (h : TransitionDirectoryCGS.Represents C raw) (model : ConcreteModel.Table raw)
    (c : PositionDirectory.Prices) {E : Listing C} (he : Aligned C E)
    {letter : Fin n → P → Bool} (b : OriginStateDirectory.Bundle C p E letter)
    (t : OriginEdgeTargets.Terminals C p b) (q : ProgramState p) (s : Fin n)
    (H : Finset (OriginArena.ExecAtom p)) (v : Choice C p s) :
    (remainingTimed C p h model c b t s v).1.map (fun j => b.vertices[j]?) =
      (OriginEdgeTargets.remaining C p E (erase C p q s H v)).map some ∧
    (remainingTimed C p h model c b t s v).2 ≤
      rowBudget a c * (OriginEdgeTargets.remaining C p E (erase C p q s H v)).length := by
  refine ⟨remainingTimed_decode C p h model c he b t q s H v, ?_⟩
  rw [← remainingTimed_length C p h model c he b t q s H v]
  exact remainingTimed_bound C p h model c b t s v

end Path2.ConcreteResponses
