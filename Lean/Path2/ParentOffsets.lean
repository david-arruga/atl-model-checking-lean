import Path2.OriginStateDirectory

/-!
One pass over a preorder list records each item's address and its structural
parent's address. The executable context has three optional references. It
does not search, compare payloads, compute list lengths or query an oracle.
The tag price is explicit; twenty fixed units conservatively charge the
record/context/list work per item in the abstract source-operation model.
-/
namespace Path2.ParentOffsets

inductive Kind where
  | root | branch | atom | choice | sink

structure Context (X : Type) where
  root : Option X
  branch : Option X
  atom : Option X

def empty {X : Type} : Context X := ⟨none, none, none⟩

def parent {X : Type} (c : Context X) : Kind → Option X
  | .root | .sink => none
  | .branch => c.root
  | .atom => c.branch
  | .choice => c.atom

def enter {X : Type} (c : Context X) : Kind → X → Context X
  | .root, x => ⟨some x, none, none⟩
  | .branch, x => ⟨c.root, some x, none⟩
  | .atom, x => ⟨c.root, c.branch, some x⟩
  | .choice, _ => c
  | .sink, _ => empty

def mapContext {X Y : Type} (f : X → Y) (c : Context X) : Context Y :=
  ⟨c.root.map f, c.branch.map f, c.atom.map f⟩

theorem parent_map {X Y : Type} (f : X → Y) (c : Context X) (k : Kind) :
    parent (mapContext f c) k = (parent c k).map f := by
  cases k <;> rfl

theorem enter_map {X Y : Type} (f : X → Y) (c : Context X) (k : Kind) (x : X) :
    mapContext f (enter c k x) = enter (mapContext f c) k (f x) := by
  cases k <;> rfl

def finish {X : Type} (tag : X → Kind) : Context X → List X → Context X
  | c, [] => c
  | c, x :: xs => finish tag (enter c (tag x) x) xs

def Follows {X : Type} (tag : X → Kind) (up : X → Option X) :
    Context X → List X → Prop
  | _, [] => True
  | c, x :: xs => parent c (tag x) = up x ∧ Follows tag up (enter c (tag x) x) xs

theorem finish_append {X : Type} (tag : X → Kind) (c : Context X) (xs ys : List X) :
    finish tag c (xs ++ ys) = finish tag (finish tag c xs) ys := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem follows_append {X : Type} (tag : X → Kind) (up : X → Option X)
    (c : Context X) (xs ys : List X) :
    Follows tag up c (xs ++ ys) ↔
      Follows tag up c xs ∧ Follows tag up (finish tag c xs) ys := by
  induction xs generalizing c with
  | nil => simp [Follows, finish]
  | cons x xs ih => simp only [List.cons_append, Follows, finish, ih, and_assoc]

theorem follows_flatMap {X Y : Type} (tag : X → Kind) (up : X → Option X)
    (I : Context X → Prop) (f : Y → List X) (ys : List Y)
    (h : ∀ y ∈ ys, ∀ c, I c → Follows tag up c (f y) ∧ I (finish tag c (f y)))
    (c : Context X) (hc : I c) :
    Follows tag up c (ys.flatMap f) ∧ I (finish tag c (ys.flatMap f)) := by
  induction ys generalizing c with
  | nil => exact ⟨trivial, hc⟩
  | cons y ys ih =>
      have hy := h y (by simp) c hc
      have ht := ih (fun z hz => h z (by simp [hz])) _ hy.2
      exact ⟨(follows_append tag up c (f y) (ys.flatMap f)).mpr ⟨hy.1, ht.1⟩,
        by simpa only [List.flatMap_cons, finish_append] using ht.2⟩

structure Entry (X : Type) where
  address : Nat
  value : X
  parentRef : Option (Nat × X)

def scanUnit (tagPrice : Nat) : Nat := tagPrice + 20

def scanTimed {X : Type} (tagPrice : Nat) (tag : X → Kind) :
    Context (Nat × X) → Nat → List X → List (Entry X) × Nat
  | _, _, [] => ([], 1)
  | c, base, x :: xs =>
      let k := tag x
      let e := Entry.mk base x (parent c k)
      let r := scanTimed tagPrice tag (enter c k (base, x)) (base + 1) xs
      (e :: r.1, r.2 + scanUnit tagPrice)

theorem scanTimed_erase {X : Type} (tagPrice : Nat) (tag : X → Kind)
    (c : Context (Nat × X)) (base : Nat) (xs : List X) :
    (scanTimed tagPrice tag c base xs).1.map Entry.value = xs := by
  induction xs generalizing c base with
  | nil => rfl
  | cons x xs ih => simp only [scanTimed, List.map_cons, ih]

theorem scanTimed_length {X : Type} (tagPrice : Nat) (tag : X → Kind)
    (c : Context (Nat × X)) (base : Nat) (xs : List X) :
    (scanTimed tagPrice tag c base xs).1.length = xs.length := by
  simpa only [List.length_map] using congrArg List.length (scanTimed_erase tagPrice tag c base xs)

theorem scanTimed_cost {X : Type} (tagPrice : Nat) (tag : X → Kind)
    (c : Context (Nat × X)) (base : Nat) (xs : List X) :
    (scanTimed tagPrice tag c base xs).2 = 1 + scanUnit tagPrice * xs.length := by
  induction xs generalizing c base with
  | nil => simp [scanTimed]
  | cons x xs ih =>
      simp only [scanTimed, ih, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

theorem scanTimed_parents {X : Type} (tagPrice : Nat) (tag : X → Kind)
    (up : X → Option X) (c : Context (Nat × X)) (base : Nat) (xs : List X)
    (h : Follows tag up (mapContext Prod.snd c) xs) :
    ∀ e ∈ (scanTimed tagPrice tag c base xs).1, e.parentRef.map Prod.snd = up e.value := by
  induction xs generalizing c base with
  | nil => simp [scanTimed]
  | cons x xs ih =>
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact (parent_map Prod.snd c (tag x)).symm.trans h.1
      · exact ih _ _ (by simpa only [enter_map] using h.2) e he

def Sound {X : Type} (vs : List X) (base : Nat) (c : Context (Nat × X)) : Prop :=
  ∀ k i x, parent c k = some (i, x) → i < base ∧ vs[i]? = some x

theorem sound_empty {X : Type} (vs : List X) (base : Nat) : Sound vs base empty := by
  intro k i x h
  cases k <;> cases h

theorem sound_enter {X : Type} (vs : List X) (base : Nat) (c : Context (Nat × X))
    (hc : Sound vs base c) (x : X) (hx : vs[base]? = some x) (k : Kind) :
    Sound vs (base + 1) (enter c k (base, x)) := by
  intro l i y h
  have old (j : Kind) (hj : parent c j = some (i, y)) :
      i < base + 1 ∧ vs[i]? = some y := by
    obtain ⟨hi, he⟩ := hc j i y hj
    exact ⟨by omega, he⟩
  cases k with
  | root =>
      cases l with
      | branch => cases h; exact ⟨by omega, hx⟩
      | root | atom | choice | sink => cases h
  | branch =>
      cases l with
      | branch => exact old .branch h
      | atom => cases h; exact ⟨by omega, hx⟩
      | root | choice | sink => cases h
  | atom =>
      cases l with
      | branch => exact old .branch h
      | atom => exact old .atom h
      | choice => cases h; exact ⟨by omega, hx⟩
      | root | sink => cases h
  | choice => exact old l h
  | sink => cases l <;> cases h

theorem scanTimed_sound {X : Type} (tagPrice : Nat) (tag : X → Kind)
    (vs : List X) (c : Context (Nat × X)) (base : Nat) (xs : List X)
    (hc : Sound vs base c)
    (hl : ∀ i (hi : i < xs.length), vs[base + i]? = some (xs[i])) :
    ∀ e ∈ (scanTimed tagPrice tag c base xs).1,
      vs[e.address]? = some e.value ∧
        ∀ i x, e.parentRef = some (i, x) → i < e.address ∧ vs[i]? = some x := by
  have hloc : ∀ i (hi : i < xs.length), vs[base + i]? = xs[i]? := by
    intro i hi
    rw [List.getElem?_eq_getElem hi]
    exact hl i hi
  clear hl
  induction xs generalizing c base with
  | nil => simp [scanTimed]
  | cons x xs ih =>
      have hx : vs[base]? = some x := by
        simpa only [Nat.add_zero, List.getElem?_cons_zero] using hloc 0 (by simp)
      have ht : ∀ i (hi : i < xs.length), vs[(base + 1) + i]? = xs[i]? := by
        intro i hi
        simpa only [List.getElem?_cons_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          using hloc (i + 1) (by simpa using Nat.succ_lt_succ hi)
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨hx, fun i y hy => hc (tag x) i y hy⟩
      · exact ih _ _ (sound_enter vs base c hc x hx (tag x)) ht e he

end Path2.ParentOffsets
