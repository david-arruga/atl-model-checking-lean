import Path2.CanonicalConstruction

/-!
Unique semantic meaning of canonical positions, and arithmetic keys for the
future state-block directory. The decoder below is a list-based SPECIFICATION;
no constant-time decoder or vertex-to-position search is claimed. Directory
allocation/filling and indexed successor rows remain separate obligations.
-/
namespace Path2.CanonicalIndex

open ATLExecutable ACGFiniteEnumeration ACGFiniteMoveVolume OriginArena

variable {P Agt S : Type}
variable (C : CGS P Agt S) (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

abbrev Index (E : Listing C) (letter : S → P → Bool) :=
  Fin (OriginCanonical.vertices C p E letter).length

def decode (E : Listing C) (letter : S → P → Bool) (i : Index C p E letter) :
    OriginGame.OVertex C p letter :=
  ⟨(OriginCanonical.vertices C p E letter)[i.val],
    (OriginCanonical.mem_vertices_iff_valid C p E letter _).mp (List.getElem_mem i.isLt)⟩

theorem decode_injective (E : Listing C) (letter : S → P → Bool) :
    Function.Injective (decode C p E letter) := by
  intro i j h
  have hv := congrArg Subtype.val h
  apply Fin.ext
  apply (List.getElem?_inj i.isLt (OriginCanonical.vertices_nodup C p E letter)).mp
  simpa only [decode, List.getElem?_eq_getElem i.isLt,
    List.getElem?_eq_getElem j.isLt] using congrArg some hv

theorem decode_surjective (E : Listing C) (letter : S → P → Bool) :
    Function.Surjective (decode C p E letter) := by
  intro v
  have hm := (OriginCanonical.mem_vertices_iff_valid C p E letter v.val).mpr v.property
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hm
  refine ⟨⟨i, hi⟩, ?_⟩
  exact Subtype.ext he

theorem decode_bijective (E : Listing C) (letter : S → P → Bool) :
    Function.Bijective (decode C p E letter) :=
  ⟨decode_injective C p E letter, decode_surjective C p E letter⟩

/-- Every semantic edge has exactly one destination position. This is an
existence/uniqueness specification, not a computational inverse. -/
theorem edge_destination_unique (E : Listing C) (letter : S → P → Bool)
    (i : Index C p E letter) (w : Vertex C p)
    (he : Edge C p letter (decode C p E letter i).val w) :
    ∃! j : Index C p E letter, (decode C p E letter j).val = w := by
  let v : OriginGame.OVertex C p letter := ⟨w, edge_target_valid C p letter he⟩
  obtain ⟨j, hj⟩ := decode_surjective C p E letter v
  refine ⟨j, congrArg Subtype.val hj, ?_⟩
  intro k hk
  apply decode_injective C p E letter
  apply Subtype.ext
  exact hk.trans (congrArg Subtype.val hj).symm

def numberedVerticesTimed (c : CanonicalConstruction.Prices) (E : Listing C)
    (letter : S → P → Bool) : List (Nat × Vertex C p) × Nat :=
  let v := CanonicalConstruction.verticesTimed C p c E letter
  let r := OriginOccurrenceIndex.numberFromTimed 0 v.1
  (r.1, v.2 + r.2 + 1)

theorem numberedVerticesTimed_erase (c : CanonicalConstruction.Prices) (E : Listing C)
    (letter : S → P → Bool) :
    (numberedVerticesTimed C p c E letter).1.map Prod.snd = OriginCanonical.vertices C p E letter := by
  simp only [numberedVerticesTimed, OriginOccurrenceIndex.numberFromTimed_erase,
    CanonicalConstruction.verticesTimed_value]

theorem numberedVerticesTimed_bound (c : CanonicalConstruction.Prices) (E : Listing C)
    (letter : S → P → Bool) :
    (numberedVerticesTimed C p c E letter).2 ≤
      24 + (c.base.arrays.reserveCell + c.base.arrays.push + 19) * p.store.next +
        (5 + (CanonicalConstruction.stateBudget c + 326) * (programStateList p).length) * moveVolume C E := by
  have hc := CanonicalConstruction.verticesTimed_bound C p c E letter
  have hl := CanonicalConstruction.verticesTimed_length C p c E letter
  simp only [numberedVerticesTimed, OriginOccurrenceIndex.numberFromTimed_cost]
  nlinarith

theorem compiled_numberedVerticesTimed_linear (c : CanonicalConstruction.Prices)
    (f : Input P (CoalitionCode Agt)) (E : Listing C) (letter : S → P → Bool) :
    (numberedVerticesTimed C (compileInput f) c E letter).2 ≤
      24 + (2 * (c.base.arrays.reserveCell + c.base.arrays.push + 19) + 5 +
        4 * (CanonicalConstruction.stateBudget c + 326)) * inputNodeCount f * moveVolume C E := by
  have h := numberedVerticesTimed_bound C (compileInput f) c E letter
  rw [ACGFiniteEnumerationSize.programStateList_length] at h
  have hq := compileInput_linear_states f
  have hr : (compileInput f).store.next ≤ 2 * inputNodeCount f := by omega
  have hmr := Nat.mul_le_mul_left (c.base.arrays.reserveCell + c.base.arrays.push + 19) hr
  have hmq := Nat.mul_le_mul_right (moveVolume C E)
    (Nat.add_le_add_left (Nat.mul_le_mul_left (CanonicalConstruction.stateBudget c + 326) hq) 5)
  have hN := inputNodeCount_pos f
  have hT := OriginOccurrenceIndex.one_le_moveVolume C E
  have hp := Nat.mul_le_mul_left
    ((c.base.arrays.reserveCell + c.base.arrays.push + 19) * (2 * inputNodeCount f)) hT
  have ht := Nat.mul_le_mul_right (moveVolume C E) (Nat.mul_le_mul_left 5 hN)
  simp only [Nat.mul_one] at hp ht
  nlinarith

/-- A direct slot for the compiler's existing allocation identifier and sign. -/
def programSlot (q : ProgramState p) : Nat := 2 * q.1.val + if q.2 then 1 else 0

theorem programSlot_lt (q : ProgramState p) : programSlot p q < 2 * p.store.next := by
  have h := q.1.isLt
  rcases q with ⟨i, b⟩
  cases b <;> simp only [programSlot, Bool.false_eq_true, if_false, if_true] <;> omega

theorem programSlot_injective : Function.Injective (programSlot p) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have hi : i.val < p.store.next := i.isLt
  have hj : j.val < p.store.next := j.isLt
  cases a <;> cases b <;> simp only [programSlot, Bool.false_eq_true, if_false, if_true] at h
  all_goals first
    | omega
    | have hij : i.val = j.val := by omega
      have he : i = j := Fin.ext hij
      cases he
      rfl

def blockSlot {n : Nat} (s : Fin n) (q : ProgramState p) : Nat :=
  s.val * (2 * p.store.next) + programSlot p q

theorem blockSlot_lt {n : Nat} (s : Fin n) (q : ProgramState p) :
    blockSlot p s q < n * (2 * p.store.next) := by
  have hq := programSlot_lt p q
  have hs : s.val + 1 ≤ n := s.isLt
  have hm := Nat.mul_le_mul_right (2 * p.store.next) hs
  simp only [blockSlot]
  nlinarith

theorem blockSlot_injective {n : Nat} (s t : Fin n) (q r : ProgramState p)
    (h : blockSlot p s q = blockSlot p t r) : s = t ∧ q = r := by
  have hq := programSlot_lt p q
  have hr := programSlot_lt p r
  have hst : s.val = t.val := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hs | ht
    · have hm := Nat.mul_le_mul_right (2 * p.store.next) (Nat.succ_le_of_lt hs)
      simp only [blockSlot] at h
      nlinarith
    · have hm := Nat.mul_le_mul_right (2 * p.store.next) (Nat.succ_le_of_lt ht)
      simp only [blockSlot] at h
      nlinarith
  have he : s = t := Fin.ext hst
  refine ⟨he, programSlot_injective p ?_⟩
  simp only [blockSlot, hst] at h
  omega

end Path2.CanonicalIndex
