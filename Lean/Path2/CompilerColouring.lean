import Path2.CompilerRank
import Path2.Colouring

/-! Candidate adapter connecting the generic priorities to actual finiteAutomaton
transitions. It does not claim that the concrete origin arena is implemented. -/
namespace Path2
namespace CompilerColouring

open ATLCompilation CompilerRank

def acceptingFlag {P Agt : Type} : Form P Agt → Bool
  | .globally false _ _ | .until true _ _ _ => true
  | _ => false

@[simp] theorem acceptingFlag_spec {P Agt : Type} (q : Form P Agt) :
    acceptingFlag q = true ↔ buchiSpec q := by
  cases q with
  | truth b => simp [acceptingFlag, buchiSpec]
  | lit b p => simp [acceptingFlag, buchiSpec]
  | conj f g => simp [acceptingFlag, buchiSpec]
  | disj f g => simp [acceptingFlag, buchiSpec]
  | next b A f => simp [acceptingFlag, buchiSpec]
  | globally b A f => cases b <;> simp [acceptingFlag, buchiSpec]
  | «until» b A f g => cases b <;> simp [acceptingFlag, buchiSpec]

def indexedRank {P Agt : Type} (root : Form P Agt) (i : CandidateIndex root) : Nat :=
  rank (candidateLabel root i)

def indexedFlag {P Agt : Type} (root : Form P Agt) (i : CandidateIndex root) : Bool :=
  acceptingFlag (candidateLabel root i)

theorem indexedFlag_spec {P Agt : Type} (root : Form P Agt)
    (i : CandidateIndex root) : indexedFlag root i = true ↔ (finiteAutomaton root).B i := by
  exact acceptingFlag_spec (candidateLabel root i)

/-- A transition has the rank/mark property required by RankedStep.
This uses actual atom occurrence; there is no hypothesis of ATL satisfaction. -/
theorem finite_rankedStep {P Agt : Type} (root : Form P Agt)
    (i : CandidateIndex root) (sigma : P → Prop)
    (a : StrategicAtom (CandidateIndex root) Agt)
    (ha : Occurs a ((finiteAutomaton root).delta i sigma)) :
    RankedStep (indexedRank root) (indexedFlag root) (.live i) (.live (atomTarget a)) := by
  rcases finite_target_descent root i sigma a ha with hlt | ⟨heq, _, _⟩
  · exact Or.inl hlt
  · right
    constructor
    · change rank (candidateLabel root (atomTarget a)) = rank (candidateLabel root i)
      rw [heq]
    · change acceptingFlag (candidateLabel root (atomTarget a)) =
        acceptingFlag (candidateLabel root i)
      rw [heq]

/-- A coarse cap is used rather than a free supplied maximum. Producing N and
rank metadata in an executable compiler still needs its own cost theorem. -/
def compiledPriority {P Agt : Type} (f : ATLForm P Agt) :
    OriginTag (CandidateIndex (normalize f false)) → Nat :=
  priority (indexedRank (normalize f false)) (indexedFlag (normalize f false))
    (inputSize f + 1)

theorem compiled_priority_bound {P Agt : Type} (f : ATLForm P Agt)
    (t : OriginTag (CandidateIndex (normalize f false))) :
    compiledPriority f t ≤ 2 * inputSize f + 5 := by
  have h := priority_bound (indexedRank (normalize f false))
    (indexedFlag (normalize f false)) (inputSize f + 1) t
  change priority (indexedRank (normalize f false))
    (indexedFlag (normalize f false)) (inputSize f + 1) t ≤ _
  omega

theorem compiled_target_priority_nondecreasing {P Agt : Type}
    (f : ATLForm P Agt) (i : CandidateIndex (normalize f false))
    (sigma : P → Prop)
    (a : StrategicAtom (CandidateIndex (normalize f false)) Agt)
    (ha : Occurs a ((finiteAutomaton (normalize f false)).delta i sigma)) :
    compiledPriority f (.live i) ≤ compiledPriority f (.live (atomTarget a)) := by
  exact priority_nondecreasing (indexedRank (normalize f false))
    (indexedFlag (normalize f false)) (inputSize f + 1)
    (compiled_candidate_rank_bound f) _ _
    (finite_rankedStep (normalize f false) i sigma a ha)

theorem compiled_configuration_even {P Agt : Type} (f : ATLForm P Agt)
    (i : CandidateIndex (normalize f false)) :
    compiledPriority f (.live i) % 2 = 0 ↔
      (finiteAutomaton (normalize f false)).B i := by
  exact (priority_even_iff_mark (indexedRank (normalize f false))
    (indexedFlag (normalize f false)) (inputSize f + 1) (.live i)).trans
    (indexedFlag_spec (normalize f false) i)

end CompilerColouring
end Path2
