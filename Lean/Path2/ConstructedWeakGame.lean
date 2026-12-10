import Path2.CappedOrigin
import Path2.GameTransport
import Path2.WeakAcceptance

/-! The weak game over the ACTUAL constructed arrays and cached vertex count.
Owner, colour, edges and initial index use stored data. Only the semantic
decoder/bijection and strategy transport use list interpretation or choice.
This is a constructed game and an initial winning characterization, not a
weak-game solving algorithm or its total cost certificate. -/
namespace Path2.ConstructedWeakGame

open ATLExecutable ACGFiniteEnumeration OriginArena OriginGame OriginWeakGame

variable {P Agt : Type} {n : Nat}
variable (C : CGS P Agt (Fin n)) (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt]
variable {E : Listing C} {letter : Fin n → P → Bool}

abbrev Index (b : CappedOrigin.Bundle C p E letter) := Fin b.values.graph.vertexCount

def position (b : CappedOrigin.Bundle C p E letter) (i : Index C p b) :
    Fin b.values.graph.states.vertices.length :=
  ⟨i.val, by rw [← b.values.graph.count_ok]; exact i.isLt⟩

/-- Specification only: executable queries never call this list decoder. -/
def decode (b : CappedOrigin.Bundle C p E letter) (i : Index C p b) : OVertex C p letter :=
  ⟨b.values.graph.states.vertices[i.val]'(position C p b i).isLt, by
    apply (OriginCanonical.mem_vertices_iff_valid C p E letter _).mp
    rw [← b.values.graph.states.vertices_ok]
    exact List.getElem_mem (position C p b i).isLt⟩

theorem decode_lookup (b : CappedOrigin.Bundle C p E letter) (i : Index C p b) :
    b.values.graph.states.vertices[i.val]? = some (decode C p b i).val :=
  List.getElem?_eq_getElem (position C p b i).isLt

theorem decode_injective (b : CappedOrigin.Bundle C p E letter) :
    Function.Injective (decode C p b) := by
  intro i j h
  have hn : b.values.graph.states.vertices.Nodup := by
    rw [b.values.graph.states.vertices_ok]
    exact OriginCanonical.vertices_nodup C p E letter
  apply Fin.ext
  apply (List.getElem?_inj (position C p b i).isLt hn).mp
  exact (decode_lookup C p b i).trans
    ((congrArg (fun v : OVertex C p letter => some v.val) h).trans (decode_lookup C p b j).symm)

theorem decode_surjective (b : CappedOrigin.Bundle C p E letter) :
    Function.Surjective (decode C p b) := by
  intro v
  have hm : v.val ∈ b.values.graph.states.vertices := by
    rw [b.values.graph.states.vertices_ok]
    exact (OriginCanonical.mem_vertices_iff_valid C p E letter v.val).mpr v.property
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hm
  refine ⟨⟨i, by rw [b.values.graph.count_ok]; exact hi⟩, ?_⟩
  exact Subtype.ext he

noncomputable def equivalence (b : CappedOrigin.Bundle C p E letter) :
    Index C p b ≃ OVertex C p letter :=
  Equiv.ofBijective (decode C p b) ⟨decode_injective C p b, decode_surjective C p b⟩

def arena (b : CappedOrigin.Bundle C p E letter) : Arena (Index C p b) where
  V_acc i := (OriginMetadata.read C p b.values i).owner = true
  V_rej i := (OriginMetadata.read C p b.values i).owner = false
  partition := by
    intro i
    cases h : (OriginMetadata.read C p b.values i).owner <;> simp [h]
  E i j := j.val ∈ IndexedAdjacency.read b.values.graph.rows i
  total := b.total_ok

def game (b : CappedOrigin.Bundle C p E letter) : Game (Index C p b) where
  arena := arena C p b
  win rho := EventuallyEven (fun k => (OriginMetadata.read C p b.values (rho k)).colour)

theorem owner_iff (b : CappedOrigin.Bundle C p E letter) (i : Index C p b) :
    (arena C p b).V_acc i ↔ (originArena C p letter).V_acc (decode C p b i) := by
  change (OriginMetadata.read C p b.values i).owner = true ↔
    ownerAcc C p (decode C p b i).val = true
  rw [OriginMetadata.read_owner C p b.values i _ (decode_lookup C p b i)]

theorem edge_iff (b : CappedOrigin.Bundle C p E letter) (i j : Index C p b) :
    (arena C p b).E i j ↔
      (originArena C p letter).E (decode C p b i) (decode C p b j) := by
  change j.val ∈ IndexedAdjacency.read b.values.graph.rows i ↔
    Edge C p letter (decode C p b i).val (decode C p b j).val
  constructor
  · intro h
    obtain ⟨v, w, hv, hw, he⟩ := (b.edge_ok i j.val).mp h
    have hv' : v = (decode C p b i).val :=
      Option.some.inj (hv.symm.trans (decode_lookup C p b i))
    have hw' : w = (decode C p b j).val :=
      Option.some.inj (hw.symm.trans (decode_lookup C p b j))
    simpa only [hv', hw'] using he
  · intro h
    exact (b.edge_ok i j.val).mpr ⟨_, _, decode_lookup C p b i, decode_lookup C p b j, h⟩

theorem colour_eq (b : CappedOrigin.Bundle C p E letter) (i : Index C p b) :
    (OriginMetadata.read C p b.values i).colour =
      originPriority C p letter b.cap (decode C p b i) :=
  OriginMetadata.read_weak_priority C p b.values i _ (decode_lookup C p b i)

theorem colour_nondecreasing (b : CappedOrigin.Bundle C p E letter) (i j : Index C p b)
    (h : (arena C p b).E i j) :
    (OriginMetadata.read C p b.values i).colour ≤ (OriginMetadata.read C p b.values j).colour := by
  rw [colour_eq, colour_eq]
  exact origin_priority_nondecreasing C p letter b.cap b.cap_ok ((edge_iff C p b i j).mp h)

theorem play_win_iff (b : CappedOrigin.Bundle C p E letter) (rho : GamePlay (Index C p b)) :
    (game C p b).win rho ↔ (weakGame C p letter b.cap).win (fun k => decode C p b (rho k)) := by
  simp only [game, weakGame, colour_eq]

theorem winningRegion_iff (b : CappedOrigin.Bundle C p E letter) (i : Index C p b) :
    WinningRegionAcc (game C p b) i ↔
      WinningRegionAcc (weakGame C p letter b.cap) (decode C p b i) :=
  GameTransport.winningAcc_iff (game C p b) (weakGame C p letter b.cap) (equivalence C p b)
    (owner_iff C p b) (edge_iff C p b) (play_win_iff C p b) i

def initial (b : CappedOrigin.Bundle C p E letter) : Index C p b :=
  ⟨OriginStateDirectory.stateOffset C p b.values.graph.states (initialState p) C.s0, by
    rw [b.values.graph.count_ok]
    exact (OriginStateDirectory.stateOffset_spec C p b.values.graph.states (initialState p) C.s0).1⟩

theorem initial_decode (b : CappedOrigin.Bundle C p E letter) :
    decode C p b (initial C p b) = WeakAcceptance.initialOrigin C p letter := by
  apply Subtype.ext
  apply Option.some.inj
  exact (decode_lookup C p b (initial C p b)).symm.trans
    (OriginStateDirectory.stateOffset_spec C p b.values.graph.states (initialState p) C.s0).2

def initialTimed (d : PositionDirectory.Prices) (b : CappedOrigin.Bundle C p E letter) :
    Index C p b × Nat := (initial C p b, d.key + d.read + 9)

theorem initialTimed_cost (d : PositionDirectory.Prices) (b : CappedOrigin.Bundle C p E letter) :
    (initialTimed C p d b).2 = d.key + d.read + 9 := rfl

theorem initial_win_iff_accepts (b : CappedOrigin.Bundle C p E letter)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a) :
    WinningRegionAcc (game C p b) (initial C p b) ↔
      AcceptsCGS C (programACG decodeCoal flipCoal p) := by
  rw [winningRegion_iff, initial_decode]
  rw [← origin_buchi_win_iff_weak_win C p letter b.cap b.cap_ok]
  rw [origin_shared_win_iff, WeakAcceptance.erase_initialOrigin]
  exact SharedIndexedGame.shared_initial_win_iff_accepts C p E letter hletter

theorem compiled_initial_win_iff_models (f : Input P (CoalitionCode Agt))
    (b : CappedOrigin.Bundle C (compileInput f) E letter)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a) :
    WinningRegionAcc (game C (compileInput f) b) (initial C (compileInput f) b) ↔
      models C C.s0 (inputMeaning decodeCoal f) :=
  (initial_win_iff_accepts C (compileInput f) b hletter).trans (boolean_input_accepts_iff f C)

/-- Actual constructor result: no supplied cap, rank table, graph or winning
certificate appears as a hypothesis. Input representation/labeling is explicit. -/
theorem prepared_initial_win_iff_models (c : OriginEdgeTargets.Prices) (a : IndexedAdjacency.Prices)
    (m : IndexedProgram.ArrayPrices) (copyCell : Nat) (f : Input P (CoalitionCode Agt))
    (E : Listing C) (letter : Fin n → P → Bool)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a) :
    let b := (CappedOrigin.prepareTimed C (compileInput f) c a m copyCell E letter).1
    WinningRegionAcc (game C (compileInput f) b) (initial C (compileInput f) b) ↔
      models C C.s0 (inputMeaning decodeCoal f) :=
  compiled_initial_win_iff_models C f
    (CappedOrigin.prepareTimed C (compileInput f) c a m copyCell E letter).1 hletter

end Path2.ConstructedWeakGame
