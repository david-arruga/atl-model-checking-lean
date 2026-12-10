import Path2.CompilerColouring
import ACGExecutableTransition
import Lean.Elab.Tactic.Omega

/-!
PATH2 program-level rank bridge.

This moves the checked M1-L0 rank argument from formula candidate indices to
PATH1's actual occurrence-based `ATLExecutable.Program`.  It uses the
existing program labels and exact executable minimal supports; it does not
introduce another ATL semantics.
-/

namespace Path2
namespace ProgramRank

open ATLCompilation ATLExecutable ACGExecutableTransition ACGMinimalSupports
open CompilerRank CompilerColouring

theorem occurs_iff_mem_atoms {X : Type} [DecidableEq X]
    (a : X) (d : PosBool X) :
    Occurs a d ↔ a ∈ atoms d := by
  induction d with
  | top => simp [Occurs, atoms]
  | bot => simp [Occurs, atoms]
  | var b => simp [Occurs, atoms]
  | and f g ihf ihg => simp [Occurs, atoms, ihf, ihg]
  | or f g ihf ihg => simp [Occurs, atoms, ihf, ihg]

def execTarget {C Q : Type} : Atom C Q → Q
  | .silent q => q
  | .box q _ => q
  | .diamond q _ => q

def execStrategic {C Q : Type} : Atom C Q → Prop
  | .silent _ => False
  | .box _ _ => True
  | .diamond _ _ => True

def programRank {P Agt : Type}
    (p : Program P (CoalitionCode Agt)) (q : ProgramState p) : Nat :=
  rank (programLabel decodeCoal p q)

def programFlag {P Agt : Type}
    (p : Program P (CoalitionCode Agt)) (q : ProgramState p) : Bool :=
  acceptingFlag (programLabel decodeCoal p q)

theorem programFlag_spec {P Agt : Type}
    (p : Program P (CoalitionCode Agt)) (q : ProgramState p) :
    programFlag p q = true ↔
      (programACG decodeCoal flipCoal p).B q := by
  rw [programFlag, acceptingFlag_spec]
  exact (programACG_buchi decodeCoal flipCoal p q).symm

/-- Every atom selected from an executable minimal support really occurs in the
evaluated local transition. -/
theorem support_atom_occurs {P Agt : Type}
    [Fintype Agt] [DecidableEq Agt]
    (p : Program P (CoalitionCode Agt)) (q : ProgramState p)
    (letter : P → Bool) (H : Finset (Atom (CoalitionCode Agt) (ProgramState p)))
    (a : Atom (CoalitionCode Agt) (ProgramState p))
    (hH : H ∈ programSupports flipCoal p q letter) (ha : a ∈ H) :
    Occurs a (evaluate (resolveRef p) letter (programSchema flipCoal p q)) := by
  change H ∈ minimalSupports
    (evaluate (resolveRef p) letter (programSchema flipCoal p q)) at hH
  have hamem : a ∈ atoms
      (evaluate (resolveRef p) letter (programSchema flipCoal p q)) :=
    minimalSupports_subset_atoms _ H hH ha
  exact (occurs_iff_mem_atoms a _).2 hamem

/-- Decode the selected executable atom into the genuine `programACG`
transition; no semantic support is assumed as an oracle. -/
theorem support_atom_occurs_programACG {P Agt : Type}
    [Fintype Agt] [DecidableEq Agt]
    (p : Program P (CoalitionCode Agt)) (q : ProgramState p)
    (letter : P → Bool) (H : Finset (Atom (CoalitionCode Agt) (ProgramState p)))
    (a : Atom (CoalitionCode Agt) (ProgramState p))
    (hH : H ∈ programSupports flipCoal p q letter) (ha : a ∈ H) :
    Occurs (Atom.decode decodeCoal a)
      ((programACG decodeCoal flipCoal p).delta q
        (fun x => letter x = true)) := by
  have ho := support_atom_occurs p q letter H a hH ha
  have hm := CompilerRank.occurs_map (Atom.decode decodeCoal) a _ ho
  rw [evaluate_correct] at hm
  exact hm

/-- Program-level version of the compiler descent theorem.  The exceptional
case is exactly a strategic continuation with the same formula label. -/
theorem support_atom_label_descent {P Agt : Type}
    [Fintype Agt] [DecidableEq Agt]
    (p : Program P (CoalitionCode Agt)) (q : ProgramState p)
    (letter : P → Bool) (H : Finset (Atom (CoalitionCode Agt) (ProgramState p)))
    (a : Atom (CoalitionCode Agt) (ProgramState p))
    (hH : H ∈ programSupports flipCoal p q letter) (ha : a ∈ H) :
    rank (programLabel decodeCoal p (execTarget a)) <
        rank (programLabel decodeCoal p q) ∨
      (programLabel decodeCoal p (execTarget a) =
          programLabel decodeCoal p q ∧
        temporal (programLabel decodeCoal p q) ∧ execStrategic a) := by
  have ho := support_atom_occurs_programACG p q letter H a hH ha
  have hm := CompilerRank.occurs_map
    (mapAtom (programLabel decodeCoal p)) (Atom.decode decodeCoal a) _ ho
  rw [programACG_transition decodeCoal flipCoal flipCoal_correct p q
    (fun x => letter x = true)] at hm
  have hd := delta_descent (programLabel decodeCoal p q)
    (fun x => letter x = true)
    (mapAtom (programLabel decodeCoal p) (Atom.decode decodeCoal a)) hm
  cases a with
  | silent target =>
      simp only [Atom.decode, mapAtom, atomTarget] at hd
      rcases hd with hlt | ⟨_, _, hstrat⟩
      · exact Or.inl hlt
      · have hfalse : False := by
          simpa [strategic] using hstrat
        exact False.elim hfalse
  | box target A =>
      simp only [Atom.decode, mapAtom, atomTarget] at hd
      rcases hd with hlt | ⟨heq, htemp, _⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, htemp, True.intro⟩
  | diamond target A =>
      simp only [Atom.decode, mapAtom, atomTarget] at hd
      rcases hd with hlt | ⟨heq, htemp, _⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, htemp, True.intro⟩

theorem program_ranked_step_of_support {P Agt : Type}
    [Fintype Agt] [DecidableEq Agt]
    (p : Program P (CoalitionCode Agt)) (q : ProgramState p)
    (letter : P → Bool) (H : Finset (Atom (CoalitionCode Agt) (ProgramState p)))
    (a : Atom (CoalitionCode Agt) (ProgramState p))
    (hH : H ∈ programSupports flipCoal p q letter) (ha : a ∈ H) :
    RankedStep (programRank p) (programFlag p)
      (.live q) (.live (execTarget a)) := by
  change programRank p (execTarget a) < programRank p q ∨
    (programRank p (execTarget a) = programRank p q ∧
      programFlag p (execTarget a) = programFlag p q)
  rcases support_atom_label_descent p q letter H a hH ha with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨by simp [programRank, heq.1],
      by simp [programFlag, heq.1]⟩

theorem program_silent_strict {P Agt : Type}
    [Fintype Agt] [DecidableEq Agt]
    (p : Program P (CoalitionCode Agt)) (q target : ProgramState p)
    (letter : P → Bool) (H : Finset (Atom (CoalitionCode Agt) (ProgramState p)))
    (hH : H ∈ programSupports flipCoal p q letter)
    (ha : Atom.silent target ∈ H) :
    programRank p target < programRank p q := by
  rcases support_atom_label_descent p q letter H (.silent target) hH ha with
    hlt | heq
  · exact hlt
  · simp [execStrategic] at heq

/-- The executable occurrence states of a compiled coded input fit the same
linear rank cap used by the written weak colouring. -/
theorem compiled_program_rank_bound {P Agt : Type}
    [Fintype Agt] [DecidableEq Agt]
    (f : Input P (CoalitionCode Agt)) (q : ProgramState (compileInput f)) :
    programRank (compileInput f) q ≤ inputNodeCount f + 1 := by
  change rank
      (programLabel decodeCoal (compileProgram (normalizeInput f false)) q) ≤
    inputNodeCount f + 1
  have hc := compiled_label_in_closure decodeCoal (normalizeInput f false) q
  have hm := (declarativeClosure_iff_candidates
    (syntaxMeaning decodeCoal (normalizeInput f false))
    (programLabel decodeCoal (compileProgram (normalizeInput f false)) q)).mp hc
  have hr := candidate_rank_bound
    (syntaxMeaning decodeCoal (normalizeInput f false))
    (programLabel decodeCoal (compileProgram (normalizeInput f false)) q) hm
  have hroot := rank_le_nodeCount
    (syntaxMeaning decodeCoal (normalizeInput f false))
  have hsize := syntaxMeaning_size decodeCoal (normalizeInput f false)
  have hnorm := normalizeInput_size f false
  omega

end ProgramRank
end Path2
