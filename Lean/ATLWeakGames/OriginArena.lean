import ATLWeakGames.ProgramRank
import ACGFiniteMoves
import ACGFiniteArena
import Lean.Elab.Tactic.Omega

/-!
# An acceptance arena with explicit origins

Each intermediate position retains its source configuration. Forgetting the origin relates
local choices to the shared acceptance arena.
-/

namespace ATLWeakGames
namespace OriginArena

open ATLExecutable ACGExecutableTransition ACGMinimalSupports ACGFiniteMoves
open ProgramRank

variable {P Agt S : Type}
variable (C : CGS P Agt S)
variable (p : Program P (CoalitionCode Agt))

abbrev ExecAtom := Atom (CoalitionCode Agt) (ProgramState p)

inductive Vertex
    (C : CGS P Agt S) (p : Program P (CoalitionCode Agt))
  | state (q : ProgramState p) (s : S)
  | support (origin : ProgramState p) (s : S) (H : Finset (ExecAtom p))
  | atom (origin : ProgramState p) (s : S) (H : Finset (ExecAtom p))
      (a : ExecAtom p)
  | boxChoice (origin : ProgramState p) (s : S) (H : Finset (ExecAtom p))
      (target : ProgramState p) (A : CoalitionCode Agt)
      (mu : CoalitionMoveCode C A s)
  | diaChoice (origin : ProgramState p) (s : S) (H : Finset (ExecAtom p))
      (target : ProgramState p) (A : CoalitionCode Agt)
      (nu : CoalitionMoveCode C (flipCoal A) s)
  | top
  | bot

def Valid [Fintype Agt] [DecidableEq Agt]
    (letter : S → P → Bool) : Vertex C p → Prop
  | .state _ _ => True
  | .support q s H => H ∈ programSupports flipCoal p q (letter s)
  | .atom q s H a =>
      H ∈ programSupports flipCoal p q (letter s) ∧ a ∈ H
  | .boxChoice q s H target A _ =>
      H ∈ programSupports flipCoal p q (letter s) ∧ Atom.box target A ∈ H
  | .diaChoice q s H target A _ =>
      H ∈ programSupports flipCoal p q (letter s) ∧ Atom.diamond target A ∈ H
  | .top | .bot => True

inductive Edge [Fintype Agt] [DecidableEq Agt] [DecidableEq S]
    (letter : S → P → Bool) : Vertex C p → Vertex C p → Prop
  | state_support (q : ProgramState p) (s : S) (H : Finset (ExecAtom p))
      (hH : H ∈ programSupports flipCoal p q (letter s)) :
      Edge letter (.state q s) (.support q s H)
  | state_bot (q : ProgramState p) (s : S) :
      Edge letter (.state q s) .bot
  | support_atom (q : ProgramState p) (s : S) (H : Finset (ExecAtom p))
      (a : ExecAtom p)
      (hH : H ∈ programSupports flipCoal p q (letter s)) (ha : a ∈ H) :
      Edge letter (.support q s H) (.atom q s H a)
  | support_top (q : ProgramState p) (s : S) (H : Finset (ExecAtom p))
      (hH : H ∈ programSupports flipCoal p q (letter s)) :
      Edge letter (.support q s H) .top
  | atom_silent (q : ProgramState p) (s : S) (H : Finset (ExecAtom p))
      (target : ProgramState p)
      (hH : H ∈ programSupports flipCoal p q (letter s))
      (ha : Atom.silent target ∈ H) :
      Edge letter (.atom q s H (.silent target)) (.state target s)
  | atom_box_choice (q : ProgramState p) (s : S) (H : Finset (ExecAtom p))
      (target : ProgramState p) (A : CoalitionCode Agt)
      (hH : H ∈ programSupports flipCoal p q (letter s))
      (ha : Atom.box target A ∈ H) (mu : CoalitionMoveCode C A s) :
      Edge letter (.atom q s H (.box target A))
        (.boxChoice q s H target A mu)
  | atom_box_bot (q : ProgramState p) (s : S) (H : Finset (ExecAtom p))
      (target : ProgramState p) (A : CoalitionCode Agt)
      (hH : H ∈ programSupports flipCoal p q (letter s))
      (ha : Atom.box target A ∈ H) :
      Edge letter (.atom q s H (.box target A)) .bot
  | atom_dia_choice (q : ProgramState p) (s : S) (H : Finset (ExecAtom p))
      (target : ProgramState p) (A : CoalitionCode Agt)
      (hH : H ∈ programSupports flipCoal p q (letter s))
      (ha : Atom.diamond target A ∈ H)
      (nu : CoalitionMoveCode C (flipCoal A) s) :
      Edge letter (.atom q s H (.diamond target A))
        (.diaChoice q s H target A nu)
  | atom_dia_top (q : ProgramState p) (s : S) (H : Finset (ExecAtom p))
      (target : ProgramState p) (A : CoalitionCode Agt)
      (hH : H ∈ programSupports flipCoal p q (letter s))
      (ha : Atom.diamond target A ∈ H) :
      Edge letter (.atom q s H (.diamond target A)) .top
  | box_response (q : ProgramState p) (s : S) (H : Finset (ExecAtom p))
      (target : ProgramState p) (A : CoalitionCode Agt)
      (hH : H ∈ programSupports flipCoal p q (letter s))
      (ha : Atom.box target A ∈ H) (mu : CoalitionMoveCode C A s) (t : S)
      (ht : t ∈ responseStates C A s mu) :
      Edge letter (.boxChoice q s H target A mu) (.state target t)
  | box_top (q : ProgramState p) (s : S) (H : Finset (ExecAtom p))
      (target : ProgramState p) (A : CoalitionCode Agt)
      (hH : H ∈ programSupports flipCoal p q (letter s))
      (ha : Atom.box target A ∈ H) (mu : CoalitionMoveCode C A s) :
      Edge letter (.boxChoice q s H target A mu) .top
  | dia_response (q : ProgramState p) (s : S) (H : Finset (ExecAtom p))
      (target : ProgramState p) (A : CoalitionCode Agt)
      (hH : H ∈ programSupports flipCoal p q (letter s))
      (ha : Atom.diamond target A ∈ H)
      (nu : CoalitionMoveCode C (flipCoal A) s) (t : S)
      (ht : t ∈ diamondResponseStates C A s nu) :
      Edge letter (.diaChoice q s H target A nu) (.state target t)
  | dia_bot (q : ProgramState p) (s : S) (H : Finset (ExecAtom p))
      (target : ProgramState p) (A : CoalitionCode Agt)
      (hH : H ∈ programSupports flipCoal p q (letter s))
      (ha : Atom.diamond target A ∈ H)
      (nu : CoalitionMoveCode C (flipCoal A) s) :
      Edge letter (.diaChoice q s H target A nu) .bot
  | top_loop : Edge letter .top .top
  | bot_loop : Edge letter .bot .bot

def tag : Vertex C p → OriginTag (ProgramState p)
  | .state q _ => .live q
  | .support q _ _ => .live q
  | .atom q _ _ _ => .live q
  | .boxChoice q _ _ _ _ _ => .live q
  | .diaChoice q _ _ _ _ _ => .live q
  | .top => .win
  | .bot => .lose

def originalMark : Vertex C p → Prop
  | .state q _ => programFlag p q = true
  | .top => True
  | _ => False

def ownerAcc : Vertex C p → Bool
  | .state _ _ => true
  | .support _ _ _ => false
  | .atom _ _ _ (.silent _) => false
  | .atom _ _ _ (.box _ _) => true
  | .atom _ _ _ (.diamond _ _) => false
  | .boxChoice _ _ _ _ _ _ => false
  | .diaChoice _ _ _ _ _ _ => true
  | .top => true
  | .bot => false

theorem edge_source_valid [Fintype Agt] [DecidableEq Agt] [DecidableEq S]
    (letter : S → P → Bool) {v w : Vertex C p}
    (h : Edge C p letter v w) : Valid C p letter v := by
  cases h <;> simp_all [Valid]

theorem edge_target_valid [Fintype Agt] [DecidableEq Agt] [DecidableEq S]
    (letter : S → P → Bool) {v w : Vertex C p}
    (h : Edge C p letter v w) : Valid C p letter w := by
  cases h <;> simp_all [Valid]

theorem valid_has_successor [Fintype Agt] [DecidableEq Agt] [DecidableEq S]
    (letter : S → P → Bool) (v : Vertex C p) (hv : Valid C p letter v) :
    ∃ w, Edge C p letter v w := by
  cases v with
  | state q s => exact ⟨.bot, .state_bot q s⟩
  | support q s H =>
      exact ⟨.top, .support_top q s H (by simpa [Valid] using hv)⟩
  | atom q s H a =>
      rcases hv with ⟨hH, ha⟩
      cases a with
      | silent target =>
          exact ⟨.state target s, .atom_silent q s H target hH ha⟩
      | box target A =>
          exact ⟨.bot, .atom_box_bot q s H target A hH ha⟩
      | diamond target A =>
          exact ⟨.top, .atom_dia_top q s H target A hH ha⟩
  | boxChoice q s H target A mu =>
      rcases hv with ⟨hH, ha⟩
      exact ⟨.top, .box_top q s H target A hH ha mu⟩
  | diaChoice q s H target A nu =>
      rcases hv with ⟨hH, ha⟩
      exact ⟨.bot, .dia_bot q s H target A hH ha nu⟩
  | top => exact ⟨.top, .top_loop⟩
  | bot => exact ⟨.bot, .bot_loop⟩

theorem edge_ranked [Fintype Agt] [DecidableEq Agt] [DecidableEq S]
    (letter : S → P → Bool) {v w : Vertex C p}
    (h : Edge C p letter v w) :
    RankedStep (programRank p) (programFlag p) (tag C p v) (tag C p w) := by
  cases h with
  | state_support q s H hH =>
      exact Or.inr ⟨rfl, rfl⟩
  | state_bot => trivial
  | support_atom q s H a hH ha =>
      exact Or.inr ⟨rfl, rfl⟩
  | support_top => trivial
  | atom_silent q s H target hH ha =>
      exact Or.inl (program_silent_strict p q target (letter s) H hH ha)
  | atom_box_choice q s H target A hH ha mu =>
      exact Or.inr ⟨rfl, rfl⟩
  | atom_box_bot => trivial
  | atom_dia_choice q s H target A hH ha nu =>
      exact Or.inr ⟨rfl, rfl⟩
  | atom_dia_top => trivial
  | box_response q s H target A hH ha mu t ht =>
      exact program_ranked_step_of_support p q (letter s) H (.box target A) hH ha
  | box_top => trivial
  | dia_response q s H target A hH ha nu t ht =>
      exact program_ranked_step_of_support p q (letter s) H (.diamond target A) hH ha
  | dia_bot => trivial
  | top_loop => trivial
  | bot_loop => trivial

theorem original_lifted (v : Vertex C p) (h : originalMark C p v) :
    liftedMark (programFlag p) (tag C p v) := by
  cases v <;> simp_all [originalMark, tag, liftedMark]

theorem edge_into_support [Fintype Agt] [DecidableEq Agt] [DecidableEq S]
    (letter : S → P → Bool) {v : Vertex C p}
    {q : ProgramState p} {s : S} {H : Finset (ExecAtom p)}
    (h : Edge C p letter v (.support q s H)) :
    v = .state q s := by
  cases h
  rfl

theorem edge_into_atom [Fintype Agt] [DecidableEq Agt] [DecidableEq S]
    (letter : S → P → Bool) {v : Vertex C p}
    {q : ProgramState p} {s : S} {H : Finset (ExecAtom p)} {a : ExecAtom p}
    (h : Edge C p letter v (.atom q s H a)) :
    v = .support q s H := by
  cases h
  rfl

theorem edge_into_boxChoice [Fintype Agt] [DecidableEq Agt] [DecidableEq S]
    (letter : S → P → Bool) {v : Vertex C p}
    {q : ProgramState p} {s : S} {H : Finset (ExecAtom p)}
    {target : ProgramState p} {A : CoalitionCode Agt}
    {mu : CoalitionMoveCode C A s}
    (h : Edge C p letter v (.boxChoice q s H target A mu)) :
    v = .atom q s H (.box target A) := by
  cases h
  rfl

theorem edge_into_diaChoice [Fintype Agt] [DecidableEq Agt] [DecidableEq S]
    (letter : S → P → Bool) {v : Vertex C p}
    {q : ProgramState p} {s : S} {H : Finset (ExecAtom p)}
    {target : ProgramState p} {A : CoalitionCode Agt}
    {nu : CoalitionMoveCode C (flipCoal A) s}
    (h : Edge C p letter v (.diaChoice q s H target A nu)) :
    v = .atom q s H (.diamond target A) := by
  cases h
  rfl

/-- Any marked auxiliary position at time at least three has an original
configuration with the same origin in the preceding three steps. -/
theorem marked_has_bounded_past [Fintype Agt] [DecidableEq Agt] [DecidableEq S]
    (letter : S → P → Bool) (play : Nat → Vertex C p)
    (legal : ∀ n, Edge C p letter (play n) (play (n + 1)))
    (m : Nat) (hm : 3 ≤ m)
    (hmark : liftedMark (programFlag p) (tag C p (play m))) :
    ∃ k, k ≤ m ∧ m ≤ k + 3 ∧ originalMark C p (play k) := by
  have hm1 : (m - 1) + 1 = m := by omega
  have hm2 : (m - 2) + 1 = m - 1 := by omega
  have hm3 : (m - 3) + 1 = m - 2 := by omega
  cases hv : play m with
  | state q s =>
      refine ⟨m, Nat.le_refl _, by omega, ?_⟩
      simpa [hv, originalMark, tag, liftedMark] using hmark
  | top =>
      exact ⟨m, Nat.le_refl _, by omega, by simp [hv, originalMark]⟩
  | bot =>
      simp [hv, tag, liftedMark] at hmark
  | support q s H =>
      have he := legal (m - 1)
      rw [hm1, hv] at he
      have hp := edge_into_support C p letter he
      refine ⟨m - 1, by omega, by omega, ?_⟩
      rw [hp]
      simpa [hv, originalMark, tag, liftedMark] using hmark
  | atom q s H a =>
      have he1 := legal (m - 1)
      rw [hm1, hv] at he1
      have hp1 := edge_into_atom C p letter he1
      have he2 := legal (m - 2)
      rw [hm2, hp1] at he2
      have hp2 := edge_into_support C p letter he2
      refine ⟨m - 2, by omega, by omega, ?_⟩
      rw [hp2]
      simpa [hv, originalMark, tag, liftedMark] using hmark
  | boxChoice q s H target A mu =>
      have he1 := legal (m - 1)
      rw [hm1, hv] at he1
      have hp1 := edge_into_boxChoice C p letter he1
      have he2 := legal (m - 2)
      rw [hm2, hp1] at he2
      have hp2 := edge_into_atom C p letter he2
      have he3 := legal (m - 3)
      rw [hm3, hp2] at he3
      have hp3 := edge_into_support C p letter he3
      refine ⟨m - 3, by omega, by omega, ?_⟩
      rw [hp3]
      simpa [hv, originalMark, tag, liftedMark] using hmark
  | diaChoice q s H target A nu =>
      have he1 := legal (m - 1)
      rw [hm1, hv] at he1
      have hp1 := edge_into_diaChoice C p letter he1
      have he2 := legal (m - 2)
      rw [hm2, hp1] at he2
      have hp2 := edge_into_atom C p letter he2
      have he3 := legal (m - 3)
      rw [hm3, hp2] at he3
      have hp3 := edge_into_support C p letter he3
      refine ⟨m - 3, by omega, by omega, ?_⟩
      rw [hp3]
      simpa [hv, originalMark, tag, liftedMark] using hmark

theorem playwise_recolouring_origin
    [Fintype Agt] [DecidableEq Agt] [DecidableEq S]
    (letter : S → P → Bool) (cap : Nat)
    (hbound : ∀ q : ProgramState p, programRank p q ≤ cap)
    (play : Nat → Vertex C p)
    (legal : ∀ n, Edge C p letter (play n) (play (n + 1))) :
    InfinitelyOften (fun n => originalMark C p (play n)) ↔
      EventuallyEven
        (fun n => priority (programRank p) (programFlag p) cap (tag C p (play n))) := by
  exact playwise_recolouring
    (programRank p) (programFlag p) cap hbound
    (tag C p) (Edge C p letter) (fun _ _ h => edge_ranked C p letter h)
    (originalMark C p) (fun v h => original_lifted C p v h)
    play legal 3 (marked_has_bounded_past C p letter play legal)

theorem compiled_playwise_recolouring
    [Fintype Agt] [DecidableEq Agt] [DecidableEq S]
    (f : Input P (CoalitionCode Agt)) (letter : S → P → Bool)
    (play : Nat → Vertex C (compileInput f))
    (legal : ∀ n, Edge C (compileInput f) letter (play n) (play (n + 1))) :
    InfinitelyOften (fun n => originalMark C (compileInput f) (play n)) ↔
      EventuallyEven (fun n =>
        priority (programRank (compileInput f)) (programFlag (compileInput f))
          (inputNodeCount f + 1) (tag C (compileInput f) (play n))) := by
  exact playwise_recolouring_origin C (compileInput f) letter
    (inputNodeCount f + 1) (compiled_program_rank_bound f) play legal


namespace Projection

def erase : Vertex C p → ACGFiniteArena.Vertex C p
  | .state q s => .state (q, s)
  | .support _ s H => .support (s, H)
  | .atom _ s _ a => .atom (s, a)
  | .boxChoice _ s _ target A mu => .boxChoice ⟨s, target, ⟨A, mu⟩⟩
  | .diaChoice _ s _ target A nu => .diaChoice ⟨s, target, ⟨A, nu⟩⟩
  | .top => .top
  | .bot => .bot

theorem owner_erase (v : Vertex C p) :
    ownerAcc C p v = ACGFiniteArena.ownerAcc C p (erase C p v) := by
  cases v with
  | state q s => rfl
  | support q s H => rfl
  | atom q s H a => cases a <;> rfl
  | boxChoice q s H target A mu => rfl
  | diaChoice q s H target A nu => rfl
  | top => rfl
  | bot => rfl

theorem originalMark_erase_buchi (v : Vertex C p) :
    originalMark C p v ↔
      ACGFiniteArena.buchiBit C p (erase C p v) = true := by
  cases v with
  | state q s =>
      simpa [originalMark, erase, ACGFiniteArena.buchiBit, programACG]
        using ProgramRank.programFlag_spec p q
  | support q s H => simp [originalMark, erase, ACGFiniteArena.buchiBit]
  | atom q s H a => simp [originalMark, erase, ACGFiniteArena.buchiBit]
  | boxChoice q s H target A mu =>
      simp [originalMark, erase, ACGFiniteArena.buchiBit]
  | diaChoice q s H target A nu =>
      simp [originalMark, erase, ACGFiniteArena.buchiBit]
  | top => simp [originalMark, erase, ACGFiniteArena.buchiBit]
  | bot => simp [originalMark, erase, ACGFiniteArena.buchiBit]

theorem edge_erase [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]
    (letter : S → P → Bool) {v w : Vertex C p}
    (h : Edge C p letter v w) :
    erase C p w ∈ ACGFiniteArena.successors C p letter (erase C p v) := by
  cases h with
  | state_support q s H hH =>
      simp [erase, ACGFiniteArena.successors, hH]
  | state_bot q s =>
      simp [erase, ACGFiniteArena.successors]
  | support_atom q s H a hH ha =>
      simp [erase, ACGFiniteArena.successors, ha]
  | support_top q s H hH =>
      simp [erase, ACGFiniteArena.successors]
  | atom_silent q s H target hH ha =>
      simp [erase, ACGFiniteArena.successors]
  | atom_box_choice q s H target A hH ha mu =>
      simp [erase, ACGFiniteArena.successors]
  | atom_box_bot q s H target A hH ha =>
      simp [erase, ACGFiniteArena.successors]
  | atom_dia_choice q s H target A hH ha nu =>
      simp [erase, ACGFiniteArena.successors]
  | atom_dia_top q s H target A hH ha =>
      simp [erase, ACGFiniteArena.successors]
  | box_response q s H target A hH ha mu t ht =>
      simp [erase, ACGFiniteArena.successors, ht]
  | box_top q s H target A hH ha mu =>
      simp [erase, ACGFiniteArena.successors]
  | dia_response q s H target A hH ha nu t ht =>
      simp [erase, ACGFiniteArena.successors, ht]
  | dia_bot q s H target A hH ha nu =>
      simp [erase, ACGFiniteArena.successors]
  | top_loop =>
      simp [erase, ACGFiniteArena.successors]
  | bot_loop =>
      simp [erase, ACGFiniteArena.successors]

/-- Every successor in the shared arena lifts to an origin-preserving successor of a valid
tagged position. -/
theorem successor_lift [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]
    (letter : S → P → Bool) (v : Vertex C p) (hv : Valid C p letter v)
    {z : ACGFiniteArena.Vertex C p}
    (hz : z ∈ ACGFiniteArena.successors C p letter (erase C p v)) :
    ∃ w, Edge C p letter v w ∧ erase C p w = z := by
  cases v with
  | state q s =>
      simp only [erase, ACGFiniteArena.successors, Finset.mem_union,
        Finset.mem_image, Finset.mem_singleton] at hz
      rcases hz with ⟨H, hH, rfl⟩ | rfl
      · exact ⟨.support q s H, .state_support q s H hH, rfl⟩
      · exact ⟨.bot, .state_bot q s, rfl⟩
  | support q s H =>
      have hH : H ∈ programSupports flipCoal p q (letter s) := by
        simpa [Valid] using hv
      simp only [erase, ACGFiniteArena.successors, Finset.mem_union,
        Finset.mem_image, Finset.mem_singleton] at hz
      rcases hz with ⟨a, ha, rfl⟩ | rfl
      · exact ⟨.atom q s H a, .support_atom q s H a hH ha, rfl⟩
      · exact ⟨.top, .support_top q s H hH, rfl⟩
  | atom q s H a =>
      rcases hv with ⟨hH, ha⟩
      cases a with
      | silent target =>
          simp only [erase, ACGFiniteArena.successors, Finset.mem_singleton] at hz
          subst z
          exact ⟨.state target s, .atom_silent q s H target hH ha, rfl⟩
      | box target A =>
          simp only [erase, ACGFiniteArena.successors, Finset.mem_union,
            Finset.mem_image, Finset.mem_singleton] at hz
          rcases hz with ⟨mu, _, rfl⟩ | rfl
          · exact ⟨.boxChoice q s H target A mu,
              .atom_box_choice q s H target A hH ha mu, rfl⟩
          · exact ⟨.bot, .atom_box_bot q s H target A hH ha, rfl⟩
      | diamond target A =>
          simp only [erase, ACGFiniteArena.successors, Finset.mem_union,
            Finset.mem_image, Finset.mem_singleton] at hz
          rcases hz with ⟨nu, _, rfl⟩ | rfl
          · exact ⟨.diaChoice q s H target A nu,
              .atom_dia_choice q s H target A hH ha nu, rfl⟩
          · exact ⟨.top, .atom_dia_top q s H target A hH ha, rfl⟩
  | boxChoice q s H target A mu =>
      rcases hv with ⟨hH, ha⟩
      simp only [erase, ACGFiniteArena.successors, Finset.mem_union,
        Finset.mem_image, Finset.mem_singleton] at hz
      rcases hz with ⟨t, ht, rfl⟩ | rfl
      · exact ⟨.state target t, .box_response q s H target A hH ha mu t ht, rfl⟩
      · exact ⟨.top, .box_top q s H target A hH ha mu, rfl⟩
  | diaChoice q s H target A nu =>
      rcases hv with ⟨hH, ha⟩
      simp only [erase, ACGFiniteArena.successors, Finset.mem_union,
        Finset.mem_image, Finset.mem_singleton] at hz
      rcases hz with ⟨t, ht, rfl⟩ | rfl
      · exact ⟨.state target t, .dia_response q s H target A hH ha nu t ht, rfl⟩
      · exact ⟨.bot, .dia_bot q s H target A hH ha nu, rfl⟩
  | top =>
      simp only [erase, ACGFiniteArena.successors, Finset.mem_singleton] at hz
      subst z
      exact ⟨.top, .top_loop, rfl⟩
  | bot =>
      simp only [erase, ACGFiniteArena.successors, Finset.mem_singleton] at hz
      subst z
      exact ⟨.bot, .bot_loop, rfl⟩

end Projection

end OriginArena
end ATLWeakGames
