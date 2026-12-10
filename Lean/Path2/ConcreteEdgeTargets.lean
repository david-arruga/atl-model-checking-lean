import Path2.ConcreteDirectories
import Path2.ConcreteResponses

/-! Concrete destinations consume the actual state directory and tuple caches.
The erased bundle below is a proof-only view; executable definitions never
construct it. Terminal offsets come from one counted traversal of the actual
vertices. Choice responses refine ConcreteResponses with the same returned
indices and counter. No semantic move/transition callback is executed. -/
namespace Path2.ConcreteEdgeTargets
open ATLExecutable ACGExecutableTransition ACGFiniteEnumeration ACGFiniteListCost
open CoalitionProfile ConcreteVertices ConcreteDirectories

variable {P : Type} {a n : Nat} (C : CGS P (Fin a) (Fin n))
variable (p : Program P (Mask a))

/-- Specification view, used only by propositions and proofs below. -/
def erasedBundle {letter : Fin n → P → Bool} (b : Bundle C p letter) :
    OriginStateDirectory.Bundle C (MaskProgram.erased p) (ConcreteModel.referenceListing C) letter where
  vertices := b.vertices.map (erase C p)
  directory := b.directory
  vertices_ok := b.vertices_ok
  lookup_ok := by
    intro q s
    obtain ⟨i, hi, hl, hv⟩ := b.lookup_ok q s
    refine ⟨i, hi, by simpa only [List.length_map] using hl, ?_⟩
    simp only [List.getElem?_map, hv, Option.map_some, erase, ConcreteCanonical.erase]

theorem query_refines (d : PositionDirectory.Prices) {letter : Fin n → P → Bool}
    (b : Bundle C p letter) (q : ProgramState p) (s : Fin n) :
    ((ConcreteDirectories.queryTimed C p d b q s).1.val,
      (ConcreteDirectories.queryTimed C p d b q s).2) =
    ((OriginStateDirectory.queryTimed C (MaskProgram.erased p) d (erasedBundle C p b) q s).1.val,
      (OriginStateDirectory.queryTimed C (MaskProgram.erased p) d (erasedBundle C p b) q s).2) := rfl

theorem query_lookup (d : PositionDirectory.Prices) {letter : Fin n → P → Bool}
    (b : Bundle C p letter) (q : ProgramState p) (s : Fin n) :
    (erasedBundle C p b).vertices[(ConcreteDirectories.queryTimed C p d b q s).1.val]? =
      some (.state q s) :=
  ConcreteResponses.query_lookup C (MaskProgram.erased p) d (erasedBundle C p b) q s

structure Terminals {letter : Fin n → P → Bool} (b : Bundle C p letter) where
  top : Nat
  bot : Nat
  top_ok : (erasedBundle C p b).vertices[top]? = some .top
  bot_ok : (erasedBundle C p b).vertices[bot]? = some .bot

def erasedTerminals {letter : Fin n → P → Bool} {b : Bundle C p letter} (t : Terminals C p b) :
    OriginEdgeTargets.Terminals C (MaskProgram.erased p) (erasedBundle C p b) :=
  ⟨t.top, t.bot, t.top_ok, t.bot_ok⟩

theorem countTimed_map {X Y : Type} (f : X → Y) (xs : List X) :
    OriginEdgeTargets.countTimed (xs.map f) = OriginEdgeTargets.countTimed xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, OriginEdgeTargets.countTimed, ih]

def terminalsTimed {letter : Fin n → P → Bool} (b : Bundle C p letter) : Terminals C p b × Nat :=
  let r := OriginEdgeTargets.countTimed b.vertices
  (⟨r.1 - 2, r.1 - 2 + 1,
    by
      rw [OriginEdgeTargets.countTimed_value]
      have ht := OriginEdgeTargets.canonical_terminals C (MaskProgram.erased p)
        (ConcreteModel.referenceListing C) letter
      rw [← b.vertices_ok] at ht
      simpa only [erasedBundle, List.length_map] using ht.1,
    by
      rw [OriginEdgeTargets.countTimed_value]
      have ht := OriginEdgeTargets.canonical_terminals C (MaskProgram.erased p)
        (ConcreteModel.referenceListing C) letter
      rw [← b.vertices_ok] at ht
      simpa only [erasedBundle, List.length_map] using ht.2⟩, r.2 + 3)

theorem terminalsTimed_refines {letter : Fin n → P → Bool} (b : Bundle C p letter) :
    (erasedTerminals C p (terminalsTimed C p b).1, (terminalsTimed C p b).2) =
      OriginEdgeTargets.terminalsTimed C (MaskProgram.erased p) (erasedBundle C p b) := by
  simp only [terminalsTimed, OriginEdgeTargets.terminalsTimed, erasedBundle, countTimed_map]
  rfl

theorem terminalsTimed_cost {letter : Fin n → P → Bool} (b : Bundle C p letter) :
    (terminalsTimed C p b).2 = 4 + 3 * b.vertices.length := by
  simp only [terminalsTimed, OriginEdgeTargets.countTimed_cost]
  omega

def responseTimed (d : PositionDirectory.Prices) {letter : Fin n → P → Bool}
    (b : Bundle C p letter) {M : Type} (ms : List M) (target : ProgramState p)
    (outcome : M → Fin n × Nat) (sink : Nat) : List Nat × Nat :=
  let answers := traverseTimed (fun m =>
    let state := outcome m
    let index := ConcreteDirectories.queryTimed C p d b target state.1
    (index.1.val, state.2 + index.2 + 2)) ms
  let result := appendTimed answers.1 [sink]
  (result.1, answers.2 + result.2 + 3)

theorem responseTimed_refines (d : PositionDirectory.Prices) {letter : Fin n → P → Bool}
    (b : Bundle C p letter) {M : Type} (ms : List M) (target : ProgramState p)
    (outcome : M → Fin n × Nat) (sink : Nat) :
    responseTimed C p d b ms target outcome sink =
      ConcreteResponses.responseTimed C (MaskProgram.erased p) d (erasedBundle C p b)
        ms target outcome sink := rfl

variable {raw : TransitionDirectory.Raw (Fin n) a n}
variable (h : TransitionDirectoryCGS.Represents C raw) (model : ConcreteModel.Table raw)

def choiceTimed (d : PositionDirectory.Prices) {letter : Fin n → P → Bool}
    (b : Bundle C p letter) (t : Terminals C p b) (s : Fin n) :
    ConcreteChoices.Choice C (MaskProgram.erased p) s → List Nat × Nat
  | .box target mask mu =>
      let complement := MaskAdapters.flipTimed mask
      let moves := ConcreteModel.movesTimed C h model s complement.1
      let answer := responseTimed C p d b moves.1 target
        (fun nu => ConcreteModel.transitionTimed C h model s mask mu nu) t.top
      (answer.1, complement.2 + moves.2 + answer.2 + 3)
  | .diamond target mask nu =>
      let moves := ConcreteModel.movesTimed C h model s mask
      let answer := responseTimed C p d b moves.1 target
        (fun mu => ConcreteModel.transitionTimed C h model s mask mu nu) t.bot
      (answer.1, moves.2 + answer.2 + 3)

theorem choiceTimed_refines (d : PositionDirectory.Prices) {letter : Fin n → P → Bool}
    (b : Bundle C p letter) (t : Terminals C p b) (s : Fin n)
    (v : ConcreteChoices.Choice C (MaskProgram.erased p) s) :
    choiceTimed C p h model d b t s v =
      ConcreteResponses.remainingTimed C (MaskProgram.erased p) h model d
        (erasedBundle C p b) (erasedTerminals C p t) s v := by
  cases v <;> rfl

def remainingTimed (d : PositionDirectory.Prices) {letter : Fin n → P → Bool}
    (b : Bundle C p letter) (t : Terminals C p b) : Vertex C p → List Nat × Nat
  | .atOrigin _ _ .state => ([t.bot], 3)
  | .atOrigin _ _ (.support _) => ([t.top], 3)
  | .atOrigin _ s (.atom _ (.silent target)) =>
      let index := ConcreteDirectories.queryTimed C p d b target s
      ([index.1.val], index.2 + 3)
  | .atOrigin _ _ (.atom _ (.box _ _)) => ([t.bot], 3)
  | .atOrigin _ _ (.atom _ (.diamond _ _)) => ([t.top], 3)
  | .atOrigin _ s (.choice _ v) => choiceTimed C p h model d b t s v
  | .top => ([t.top], 3)
  | .bot => ([t.bot], 3)

theorem remainingTimed_decode (d : PositionDirectory.Prices) {letter : Fin n → P → Bool}
    (b : Bundle C p letter) (t : Terminals C p b) (v : Vertex C p) :
    (remainingTimed C p h model d b t v).1.map (fun j => (erasedBundle C p b).vertices[j]?) =
      (OriginEdgeTargets.remaining C (MaskProgram.erased p) (ConcreteModel.referenceListing C)
        (erase C p v)).map some := by
  cases v with
  | top => exact congrArg (fun x => [x]) t.top_ok
  | bot => exact congrArg (fun x => [x]) t.bot_ok
  | atOrigin q s v =>
      cases v with
      | state => exact congrArg (fun x => [x]) t.bot_ok
      | support H => exact congrArg (fun x => [x]) t.top_ok
      | atom H x =>
          cases x <;> simp only [remainingTimed, erase, ConcreteCanonical.erase,
            MaskCanonical.atomErase, PayloadMap.atom, OriginEdgeTargets.remaining, List.map_cons, List.map_nil,
            query_lookup, t.top_ok, t.bot_ok]
      | choice H v =>
          simp only [remainingTimed, erase, ConcreteCanonical.erase, choiceTimed_refines]
          exact ConcreteResponses.remainingTimed_decode C (MaskProgram.erased p) h model d
            (ConcreteModel.referenceListing_aligned C) (erasedBundle C p b)
            (erasedTerminals C p t) q s (MaskSupports.supportErase p H) v

theorem remainingTimed_length (d : PositionDirectory.Prices) {letter : Fin n → P → Bool}
    (b : Bundle C p letter) (t : Terminals C p b) (v : Vertex C p) :
    (remainingTimed C p h model d b t v).1.length =
      (OriginEdgeTargets.remaining C (MaskProgram.erased p) (ConcreteModel.referenceListing C)
        (erase C p v)).length := by
  simpa only [List.length_map] using congrArg List.length
    (remainingTimed_decode C p h model d b t v)

theorem remainingTimed_bound (d : PositionDirectory.Prices) {letter : Fin n → P → Bool}
    (b : Bundle C p letter) (t : Terminals C p b) (v : Vertex C p) :
    (remainingTimed C p h model d b t v).2 ≤ ConcreteResponses.rowBudget a d *
      (OriginEdgeTargets.remaining C (MaskProgram.erased p) (ConcreteModel.referenceListing C)
        (erase C p v)).length := by
  cases v with
  | atOrigin q s v =>
      cases v with
      | choice H v =>
          simp only [remainingTimed, erase, ConcreteCanonical.erase, choiceTimed_refines]
          exact (ConcreteResponses.remainingTimed_correct_cost C (MaskProgram.erased p) h model d
            (ConcreteModel.referenceListing_aligned C) (erasedBundle C p b)
            (erasedTerminals C p t) q s (MaskSupports.supportErase p H) v).2
      | atom H x =>
          cases x <;> simp only [remainingTimed, erase, ConcreteCanonical.erase,
            MaskCanonical.atomErase, PayloadMap.atom, OriginEdgeTargets.remaining, ConcreteDirectories.queryTimed_cost,
            List.length_cons, List.length_nil, ConcreteResponses.rowBudget, ConcreteResponses.lookupPrice] <;> omega
      | state | support =>
          simp only [remainingTimed, erase, ConcreteCanonical.erase, OriginEdgeTargets.remaining,
            List.length_cons, List.length_nil, ConcreteResponses.rowBudget]
          omega
  | top | bot =>
      simp only [remainingTimed, erase, OriginEdgeTargets.remaining,
        List.length_cons, List.length_nil, ConcreteResponses.rowBudget]
      omega

theorem indices_eq_of_decode {X : Type} (vs : List X) (hn : vs.Nodup)
    (xs ys : List Nat) (ws : List X)
    (hx : xs.map (fun i => vs[i]?) = ws.map some)
    (hy : ys.map (fun i => vs[i]?) = ws.map some) : xs = ys := by
  induction xs generalizing ys ws with
  | nil =>
      cases ys with
      | nil => rfl
      | cons j ys =>
          have hl := congrArg List.length (hx.trans hy.symm)
          simp only [List.length_map, List.length_nil, List.length_cons] at hl
          omega
  | cons i xs ih =>
      cases ys with
      | nil =>
          have hx' := congrArg List.length hx
          have hy' := congrArg List.length hy
          simp only [List.length_map, List.length_cons, List.length_nil] at hx' hy'
          omega
      | cons j ys =>
          cases ws with
          | nil => simp at hx
          | cons w ws =>
              simp only [List.map_cons] at hx hy
              have hx' := List.cons.inj hx
              have hy' := List.cons.inj hy
              have hij := OriginEdgeTargets.lookup_unique vs hn i j w hx'.1 hy'.1
              subst j
              exact congrArg (List.cons i) (ih ys ws hx'.2 hy'.2)

/-- Exact ordered destination indices, for any prices in the reference evaluator. -/
theorem remainingTimed_refines (d : PositionDirectory.Prices) (c : OriginEdgeTargets.Prices)
    {letter : Fin n → P → Bool} (b : Bundle C p letter) (t : Terminals C p b) (v : Vertex C p) :
    (remainingTimed C p h model d b t v).1 =
      (OriginEdgeTargets.remainingTimed C (MaskProgram.erased p) c
        (erasedBundle C p b) (erasedTerminals C p t) (erase C p v)).1 := by
  apply indices_eq_of_decode (erasedBundle C p b).vertices
    (by rw [(erasedBundle C p b).vertices_ok]; exact OriginCanonical.vertices_nodup _ _ _ _)
    _ _ (OriginEdgeTargets.remaining C (MaskProgram.erased p) (ConcreteModel.referenceListing C) (erase C p v))
  · exact remainingTimed_decode C p h model d b t v
  · exact OriginEdgeTargets.remainingTimed_decode C (MaskProgram.erased p) c
      (erasedBundle C p b) (erasedTerminals C p t) (erase C p v)

end Path2.ConcreteEdgeTargets
