import ATLCompilation

/-!
Candidate sources for the PATH2 rank bridge.
Imports the ACTUAL PATH1 Form, negate, deltaSpec, finiteAutomaton and
finite_delta_labels. It does not redeclare ATL syntax or assume compilation
correctness. This file has not been elaborated in the delivery environment.
-/
namespace Path2
namespace CompilerRank

open ATLCompilation

/-- The measure of MAIN_MEJORADO, not the size of a printed formula. -/
def rank {P Agt : Type} : Form P Agt → Nat
  | .truth _ | .lit _ _ => 0
  | .next _ _ f | .globally _ _ f => 1 + rank f
  | .conj f g | .disj f g | .until _ _ f g => 1 + rank f + rank g

def temporal {P Agt : Type} : Form P Agt → Prop
  | .globally _ _ _ | .until _ _ _ _ => True
  | _ => False

def strategic {Q Agt : Type} : StrategicAtom Q Agt → Prop
  | .silent _ => False
  | .box _ _ | .diamond _ _ => True

/-- Syntactic occurrence, irrespective of which Boolean support a run picks. -/
def Occurs {X : Type} (a : X) : PosBool X → Prop
  | .top | .bot => False
  | .var b => a = b
  | .and f g | .or f g => Occurs a f ∨ Occurs a g

@[simp] theorem rank_negate {P Agt : Type} (f : Form P Agt) :
    rank (negate f) = rank f := by
  induction f <;> simp_all [rank, negate]

theorem rank_le_nodeCount {P Agt : Type} (f : Form P Agt) :
    rank f ≤ nodeCount f := by
  induction f <;> simp_all only [rank, nodeCount] <;> omega

/-- All emitted atoms, including atoms in alternatives never chosen by a run.
The exceptional case states label equality, temporality AND strategic motion. -/
theorem delta_descent {P Agt : Type} (q : Form P Agt) (sigma : P → Prop)
    (a : StrategicAtom (Form P Agt) Agt) (ha : Occurs a (deltaSpec q sigma)) :
    rank (atomTarget a) < rank q ∨
      (atomTarget a = q ∧ temporal q ∧ strategic a) := by
  classical
  cases q with
  | truth b => cases b <;> simp [deltaSpec, Occurs] at ha
  | lit b p =>
      simp only [deltaSpec] at ha
      split at ha <;> simp [Occurs] at ha
  | conj f g =>
      change a = .silent f ∨ a = .silent g at ha
      rcases ha with rfl | rfl
      · left; simp only [rank, atomTarget]; omega
      · left; simp only [rank, atomTarget]; omega
  | disj f g =>
      change a = .silent f ∨ a = .silent g at ha
      rcases ha with rfl | rfl
      · left; simp only [rank, atomTarget]; omega
      · left; simp only [rank, atomTarget]; omega
  | next b A f =>
      cases b
      · change a = .box f A at ha
        subst a
        left
        simp only [atomTarget, rank]
        omega
      · change a = .diamond (negate f) (complement A) at ha
        subst a
        left
        simp only [atomTarget, rank, rank_negate]
        omega
  | globally b A f =>
      cases b
      · change a = .silent f ∨ a = .box (.globally false A f) A at ha
        rcases ha with rfl | rfl
        · left; simp only [atomTarget, rank]; omega
        · exact Or.inr ⟨rfl, True.intro, True.intro⟩
      · change a = .silent (negate f) ∨
          a = .diamond (.globally true A f) (complement A) at ha
        rcases ha with rfl | rfl
        · left; simp only [atomTarget, rank, rank_negate]; omega
        · exact Or.inr ⟨rfl, True.intro, True.intro⟩
  | «until» b A f g =>
      cases b
      · change a = .silent g ∨
          (a = .silent f ∨ a = .box (.until false A f g) A) at ha
        rcases ha with rfl | rfl | rfl
        · left; simp only [atomTarget, rank]; omega
        · left; simp only [atomTarget, rank]; omega
        · exact Or.inr ⟨rfl, True.intro, True.intro⟩
      · change a = .silent (negate g) ∨
          (a = .silent (negate f) ∨
            a = .diamond (.until true A f g) (complement A)) at ha
        rcases ha with rfl | rfl | rfl
        · left; simp only [atomTarget, rank, rank_negate]; omega
        · left; simp only [atomTarget, rank, rank_negate]; omega
        · exact Or.inr ⟨rfl, True.intro, True.intro⟩

theorem silent_strict {P Agt : Type} (q r : Form P Agt) (sigma : P → Prop)
    (h : Occurs (.silent r) (deltaSpec q sigma)) : rank r < rank q := by
  rcases delta_descent q sigma (.silent r) h with hlt | ⟨_, _, hbad⟩
  · exact hlt
  · exact False.elim hbad

theorem candidate_rank_bound {P Agt : Type} (f q : Form P Agt)
    (hq : q ∈ closureCandidates f) : rank q ≤ rank f + 1 := by
  induction f generalizing q with
  | truth b =>
      simp only [closureCandidates, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · simp [rank]
      · simp [rank_negate, rank]
  | lit b p =>
      simp only [closureCandidates, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · simp [rank]
      · simp [rank_negate, rank]
  | conj f g ihf ihg =>
      simp only [closureCandidates, List.mem_cons, List.mem_append] at hq
      rcases hq with rfl | rfl | hf | hg
      · omega
      · rw [rank_negate]; omega
      · have h := ihf q hf; simp only [rank]; omega
      · have h := ihg q hg; simp only [rank]; omega
  | disj f g ihf ihg =>
      simp only [closureCandidates, List.mem_cons, List.mem_append] at hq
      rcases hq with rfl | rfl | hf | hg
      · omega
      · rw [rank_negate]; omega
      · have h := ihf q hf; simp only [rank]; omega
      · have h := ihg q hg; simp only [rank]; omega
  | next b A f ih =>
      simp only [closureCandidates, List.mem_cons] at hq
      rcases hq with rfl | rfl | hf
      · omega
      · rw [rank_negate]; omega
      · have h := ih q hf; simp only [rank]; omega
  | globally b A f ih =>
      simp only [closureCandidates, List.mem_cons] at hq
      rcases hq with rfl | rfl | rfl | rfl | hf
      · omega
      · rw [rank_negate]; omega
      · simp only [rank]; omega
      · simp only [rank]; omega
      · have h := ih q hf; simp only [rank]; omega
  | «until» b A f g ihf ihg =>
      simp only [closureCandidates, List.mem_cons, List.mem_append] at hq
      rcases hq with rfl | rfl | rfl | rfl | hf | hg
      · omega
      · rw [rank_negate]; omega
      · simp only [rank]; omega
      · simp only [rank]; omega
      · have h := ihf q hf; simp only [rank]; omega
      · have h := ihg q hg; simp only [rank]; omega

theorem compiled_candidate_rank_bound {P Agt : Type} (f : ATLForm P Agt)
    (i : CandidateIndex (normalize f false)) :
    rank (candidateLabel (normalize f false) i) ≤ inputSize f + 1 := by
  have hc := candidate_rank_bound (normalize f false) _
    (candidateLabel_mem (normalize f false) i)
  have hr := rank_le_nodeCount (normalize f false)
  have hn := normalize_size_le f false
  omega

theorem occurs_map {X Y : Type} (m : X → Y) (a : X) (d : PosBool X)
    (h : Occurs a d) : Occurs (m a) (mapPosBool m d) := by
  induction d with
  | top => exact False.elim h
  | bot => exact False.elim h
  | var b =>
      change a = b at h
      subst b
      exact rfl
  | and d e ihd ihe =>
      rcases h with hd | he
      · exact Or.inl (ihd hd)
      · exact Or.inr (ihe he)
  | or d e ihd ihe =>
      rcases h with hd | he
      · exact Or.inl (ihd hd)
      · exact Or.inr (ihe he)

@[simp] theorem atomTarget_map {Q R Agt : Type} (m : Q → R)
    (a : StrategicAtom Q Agt) : atomTarget (mapAtom m a) = m (atomTarget a) := by
  cases a <;> rfl

@[simp] theorem strategic_map {Q R Agt : Type} (m : Q → R)
    (a : StrategicAtom Q Agt) : strategic (mapAtom m a) ↔ strategic a := by
  cases a <;> rfl

/-- Actual finiteAutomaton transitions, using the inherited round-trip theorem.
Equal labels need not be equal candidate indices. -/
theorem finite_target_descent {P Agt : Type} (root : Form P Agt)
    (i : CandidateIndex root) (sigma : P → Prop)
    (a : StrategicAtom (CandidateIndex root) Agt)
    (ha : Occurs a ((finiteAutomaton root).delta i sigma)) :
    rank (candidateLabel root (atomTarget a)) < rank (candidateLabel root i) ∨
      (candidateLabel root (atomTarget a) = candidateLabel root i ∧
        temporal (candidateLabel root i) ∧ strategic a) := by
  have hm := occurs_map (mapAtom (candidateLabel root)) a
    ((finiteAutomaton root).delta i sigma) ha
  rw [finite_delta_labels] at hm
  have hd := delta_descent (candidateLabel root i) sigma
    (mapAtom (candidateLabel root) a) hm
  simpa only [atomTarget_map, strategic_map] using hd

end CompilerRank
end Path2
