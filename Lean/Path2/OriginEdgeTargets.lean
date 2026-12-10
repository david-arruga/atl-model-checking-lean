import Path2.OriginEdgeMass

/-! Counted state/terminal destinations. The directory is actually prepared by
the caller's composed execution. Sink addresses are computed from one counted
length traversal. All list lookups below occur only in specifications/proofs.
Move retrieval, complement, move combination and transition prices are explicit.
-/
namespace Path2.OriginEdgeTargets

open ATLExecutable ACGFiniteMoves ACGFiniteEnumeration ACGFiniteListCost OriginArena

def countTimed {X : Type} : List X → Nat × Nat
  | [] => (0, 1)
  | _ :: xs => let r := countTimed xs; (r.1 + 1, r.2 + 3)

theorem countTimed_value {X : Type} (xs : List X) : (countTimed xs).1 = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [countTimed, ih, List.length_cons]

theorem countTimed_cost {X : Type} (xs : List X) : (countTimed xs).2 = 1 + 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [countTimed, ih, List.length_cons]; omega

theorem append_two_at {X : Type} (xs : List X) (x y : X) :
    (xs ++ [x, y])[xs.length]? = some x ∧
      (xs ++ [x, y])[xs.length + 1]? = some y := by
  induction xs with
  | nil => simp
  | cons z xs ih => simpa only [List.cons_append, List.length_cons, List.getElem?_cons_succ] using ih

theorem lookup_unique {X : Type} (xs : List X) (hn : xs.Nodup) (i j : Nat) (x : X)
    (hi : xs[i]? = some x) (hj : xs[j]? = some x) : i = j := by
  obtain ⟨hb, _⟩ := List.getElem?_eq_some_iff.mp hi
  exact (List.getElem?_inj hb hn).mp (hi.trans hj.symm)

structure Prices where
  preparation : OriginStateDirectory.Prices
  tag : Nat
  moves : Nat
  flip : Nat
  combine : Nat
  transition : Nat

def lookupPrice (c : Prices) : Nat := c.preparation.directory.key + c.preparation.directory.read + 8
def rowBudget (c : Prices) : Nat := lookupPrice c + c.combine + c.transition + c.moves + c.flip + 20

variable {P Agt : Type} {n : Nat}
variable (C : CGS P Agt (Fin n)) (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt]

structure Terminals {E : Listing C} {letter : Fin n → P → Bool}
    (b : OriginStateDirectory.Bundle C p E letter) where
  top : Nat
  bot : Nat
  top_ok : b.vertices[top]? = some .top
  bot_ok : b.vertices[bot]? = some .bot

theorem canonical_terminals (E : Listing C) (letter : Fin n → P → Bool) :
    let vs := OriginCanonical.vertices C p E letter
    vs[vs.length - 2]? = some .top ∧ vs[vs.length - 2 + 1]? = some .bot := by
  simp only [OriginCanonical.vertices, List.length_append, List.length_cons, List.length_nil,
    Nat.add_zero, Nat.add_sub_cancel]
  exact append_two_at _ _ _

def terminalsTimed {E : Listing C} {letter : Fin n → P → Bool}
    (b : OriginStateDirectory.Bundle C p E letter) : Terminals C p b × Nat :=
  let r := countTimed b.vertices
  (⟨r.1 - 2, r.1 - 2 + 1,
    by rw [countTimed_value, b.vertices_ok]; exact (canonical_terminals C p E letter).1,
    by rw [countTimed_value, b.vertices_ok]; exact (canonical_terminals C p E letter).2⟩,
    r.2 + 3)

theorem terminalsTimed_cost {E : Listing C} {letter : Fin n → P → Bool}
    (b : OriginStateDirectory.Bundle C p E letter) :
    (terminalsTimed C p b).2 = 4 + 3 * b.vertices.length := by
  simp only [terminalsTimed, countTimed_cost]; omega

def remaining (E : Listing C) : Vertex C p → List (Vertex C p)
  | .state _ _ => [.bot]
  | .support _ _ _ => [.top]
  | .atom _ s _ (.silent target) => [.state target s]
  | .atom _ _ _ (.box _ _) => [.bot]
  | .atom _ _ _ (.diamond _ _) => [.top]
  | .boxChoice _ s _ target A mu =>
      (E.moves (flipCoal A) s).map
        (fun nu => .state target (C.tau s (combineCodes C A s mu nu))) ++ [.top]
  | .diaChoice _ s _ target A nu =>
      (E.moves A s).map
        (fun mu => .state target (C.tau s (combineCodes C A s mu nu))) ++ [.bot]
  | .top => [.top]
  | .bot => [.bot]

theorem remaining_subset (E : Listing C) (letter : Fin n → P → Bool) (v w : Vertex C p)
    (h : w ∈ remaining C p E v) : w ∈ OriginEnumeration.successorList C p E letter v := by
  cases v with
  | state q s =>
      have hw : w = .bot := List.mem_singleton.mp h
      subst w; simp [OriginEnumeration.successorList]
  | support q s H =>
      have hw : w = .top := List.mem_singleton.mp h
      subst w; simp [OriginEnumeration.successorList]
  | atom q s H a =>
      cases a with
      | silent => exact h
      | box =>
          have hw : w = .bot := List.mem_singleton.mp h
          subst w; simp [OriginEnumeration.successorList]
      | diamond =>
          have hw : w = .top := List.mem_singleton.mp h
          subst w; simp [OriginEnumeration.successorList]
  | boxChoice => exact h
  | diaChoice => exact h
  | top => exact h
  | bot => exact h

theorem edge_split (E : Listing C) (letter : Fin n → P → Bool) {v w : Vertex C p}
    (h : Edge C p letter v w) :
    OriginParentOffsets.parentVertex C p w = some v ∨ w ∈ remaining C p E v := by
  have hh := OriginEnumeration.edge_mem_successorList C p E letter h
  cases h with
  | state_support => exact Or.inl rfl
  | support_atom => exact Or.inl rfl
  | atom_box_choice => exact Or.inl rfl
  | atom_dia_choice => exact Or.inl rfl
  | atom_silent => exact Or.inr hh
  | box_response => exact Or.inr hh
  | dia_response => exact Or.inr hh
  | state_bot | support_top | atom_box_bot | atom_dia_top |
      box_top | dia_bot | top_loop | bot_loop => exact Or.inr (by simp [remaining])

theorem remaining_length_le (E : Listing C) (letter : Fin n → P → Bool) (v : Vertex C p) :
    (remaining C p E v).length ≤ (OriginEnumeration.successorList C p E letter v).length := by
  cases v with
  | atom q s H a => cases a <;> simp [remaining, OriginEnumeration.successorList]
  | _ => simp [remaining, OriginEnumeration.successorList]

theorem successor_length_pos (E : Listing C) (letter : Fin n → P → Bool) (v : Vertex C p) :
    1 ≤ (OriginEnumeration.successorList C p E letter v).length := by
  cases v with
  | atom q s H a => cases a <;> simp [OriginEnumeration.successorList]
  | _ => simp [OriginEnumeration.successorList]

theorem query_lookup (c : Prices) {E : Listing C} {letter : Fin n → P → Bool}
    (b : OriginStateDirectory.Bundle C p E letter) (q : ProgramState p) (s : Fin n) :
    b.vertices[(OriginStateDirectory.queryTimed C p c.preparation.directory b q s).1.val]? =
      some (.state q s) :=
  (OriginStateDirectory.stateOffset_spec C p b q s).2

def responseTimed (c : Prices) {E : Listing C} {letter : Fin n → P → Bool}
    (b : OriginStateDirectory.Bundle C p E letter) {M : Type} (ms : List M)
    (target : ProgramState p) (outcome : M → Fin n) (sink : Nat) : List Nat × Nat :=
  let r := traverseTimed (fun m =>
    let q := OriginStateDirectory.queryTimed C p c.preparation.directory b target (outcome m)
    (q.1.val, q.2 + c.combine + c.transition + 2)) ms
  let a := appendTimed r.1 [sink]
  (a.1, r.2 + a.2 + 3)

theorem responseTimed_cost (c : Prices) {E : Listing C} {letter : Fin n → P → Bool}
    (b : OriginStateDirectory.Bundle C p E letter) {M : Type} (ms : List M)
    (target : ProgramState p) (outcome : M → Fin n) (sink : Nat) :
    (responseTimed C p c b ms target outcome sink).2 =
      5 + (lookupPrice c + c.combine + c.transition + 8) * ms.length := by
  change (mapSinkTimed (lookupPrice c + c.combine + c.transition + 2)
    (fun m => (OriginStateDirectory.queryTimed C p c.preparation.directory b target (outcome m)).1.val)
    ms sink).2 = _
  rw [mapSinkTimed_cost]

theorem responseTimed_decode (c : Prices) {E : Listing C} {letter : Fin n → P → Bool}
    (b : OriginStateDirectory.Bundle C p E letter) {M : Type} (ms : List M)
    (target : ProgramState p) (outcome : M → Fin n) (sink : Nat) (v : Vertex C p)
    (hs : b.vertices[sink]? = some v) :
    ((responseTimed C p c b ms target outcome sink).1.map (fun j => b.vertices[j]?)) =
      (ms.map (fun m => Vertex.state target (outcome m)) ++ [v]).map some := by
  simp only [responseTimed, appendTimed_value, traverseTimed_value,
    List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
    query_lookup, hs]

def remainingTimed (c : Prices) {E : Listing C} {letter : Fin n → P → Bool}
    (b : OriginStateDirectory.Bundle C p E letter) (t : Terminals C p b) :
    Vertex C p → List Nat × Nat
  | .state _ _ => ([t.bot], 3)
  | .support _ _ _ => ([t.top], 3)
  | .atom _ s _ (.silent target) =>
      let q := OriginStateDirectory.queryTimed C p c.preparation.directory b target s
      ([q.1.val], q.2 + 3)
  | .atom _ _ _ (.box _ _) => ([t.bot], 3)
  | .atom _ _ _ (.diamond _ _) => ([t.top], 3)
  | .boxChoice _ s _ target A mu =>
      let r := responseTimed C p c b (E.moves (flipCoal A) s) target
        (fun nu => C.tau s (combineCodes C A s mu nu)) t.top
      (r.1, r.2 + c.moves + c.flip + 3)
  | .diaChoice _ s _ target A nu =>
      let r := responseTimed C p c b (E.moves A s) target
        (fun mu => C.tau s (combineCodes C A s mu nu)) t.bot
      (r.1, r.2 + c.moves + c.flip + 3)
  | .top => ([t.top], 3)
  | .bot => ([t.bot], 3)

theorem remainingTimed_decode (c : Prices) {E : Listing C} {letter : Fin n → P → Bool}
    (b : OriginStateDirectory.Bundle C p E letter) (t : Terminals C p b) (v : Vertex C p) :
    ((remainingTimed C p c b t v).1.map (fun j => b.vertices[j]?)) =
      (remaining C p E v).map some := by
  cases v with
  | boxChoice => exact responseTimed_decode C p c b _ _ _ _ _ t.top_ok
  | diaChoice => exact responseTimed_decode C p c b _ _ _ _ _ t.bot_ok
  | atom q s H a =>
      cases a <;> simp only [remainingTimed, remaining, List.map_cons, List.map_nil,
        query_lookup, t.top_ok, t.bot_ok]
  | _ => simp only [remainingTimed, remaining, List.map_cons, List.map_nil, t.top_ok, t.bot_ok]

theorem remainingTimed_length (c : Prices) {E : Listing C} {letter : Fin n → P → Bool}
    (b : OriginStateDirectory.Bundle C p E letter) (t : Terminals C p b) (v : Vertex C p) :
    (remainingTimed C p c b t v).1.length = (remaining C p E v).length := by
  simpa only [List.length_map] using congrArg List.length (remainingTimed_decode C p c b t v)

theorem remainingTimed_bound (c : Prices) {E : Listing C} {letter : Fin n → P → Bool}
    (b : OriginStateDirectory.Bundle C p E letter) (t : Terminals C p b) (v : Vertex C p) :
    (remainingTimed C p c b t v).2 ≤ rowBudget c * (remaining C p E v).length := by
  have hr (m : Nat) : 5 + (lookupPrice c + c.combine + c.transition + 8) * m +
      c.moves + c.flip + 3 ≤ rowBudget c * (m + 1) := by
    have hm := Nat.mul_le_mul_right m
      (show lookupPrice c + c.combine + c.transition + 8 ≤ rowBudget c by unfold rowBudget; omega)
    have hc : 5 + c.moves + c.flip + 3 ≤ rowBudget c := by unfold rowBudget; omega
    nlinarith
  cases v with
  | atom q s H a =>
      cases a <;> simp only [remainingTimed, remaining, OriginStateDirectory.queryTimed_cost,
        List.length_cons, List.length_nil, rowBudget, lookupPrice] <;> omega
  | boxChoice | diaChoice =>
      simp only [remainingTimed, responseTimed_cost, remaining, List.length_append, List.length_map,
        List.length_cons, List.length_nil]
      exact hr _
  | _ =>
      simp only [remainingTimed, remaining, List.length_cons, List.length_nil, rowBudget]
      omega

theorem remainingTimed_sound (c : Prices) {E : Listing C} {letter : Fin n → P → Bool}
    (b : OriginStateDirectory.Bundle C p E letter) (t : Terminals C p b) (v : Vertex C p)
    (j : Nat) (hj : j ∈ (remainingTimed C p c b t v).1) :
    ∃ w ∈ remaining C p E v, b.vertices[j]? = some w := by
  have hm : b.vertices[j]? ∈ (remainingTimed C p c b t v).1.map (fun k => b.vertices[k]?) :=
    List.mem_map.mpr ⟨j, hj, rfl⟩
  rw [remainingTimed_decode] at hm
  obtain ⟨w, hw, he⟩ := List.mem_map.mp hm
  exact ⟨w, hw, he.symm⟩

theorem remainingTimed_complete (c : Prices) {E : Listing C} {letter : Fin n → P → Bool}
    (b : OriginStateDirectory.Bundle C p E letter) (t : Terminals C p b) (v w : Vertex C p)
    (hw : w ∈ remaining C p E v) :
    ∃ j ∈ (remainingTimed C p c b t v).1, b.vertices[j]? = some w := by
  have hm : some w ∈ (remaining C p E v).map some := List.mem_map.mpr ⟨w, hw, rfl⟩
  rw [← remainingTimed_decode C p c b t v] at hm
  exact List.mem_map.mp hm

end Path2.OriginEdgeTargets
