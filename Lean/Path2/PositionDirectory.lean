import Path2.CanonicalIndex
import Init.Data.Array.Lemmas

/-!
One pass over an actual list records selected positions in an array. Keys are
bounded array slots, not vertex searches. The counter charges initialization,
key computation, position increments and a conservative write charge per item.
Primitive prices are abstract; backend copy-on-write/allocator costs are not
proved here. Proof-only list indexing never runs inside the scan or lookup.
-/
namespace Path2.PositionDirectory

structure Prices where
  initCell : Nat
  key : Nat
  write : Nat
  read : Nat

def scanUnit (c : Prices) : Nat := c.key + c.write + 6

structure Directory (n : Nat) where
  data : Array (Option Nat)
  size_ok : data.size = n

def empty (n : Nat) : Directory n :=
  ⟨Array.replicate n none, by simp⟩

def read {n : Nat} (d : Directory n) (i : Fin n) : Option Nat :=
  d.data[i.val]'(by rw [d.size_ok]; exact i.isLt)

def write {n : Nat} (d : Directory n) (i : Fin n) (v : Nat) : Directory n :=
  ⟨d.data.set i.val (some v) (by rw [d.size_ok]; exact i.isLt), by simp [d.size_ok]⟩

theorem read_empty {n : Nat} (i : Fin n) : read (empty n) i = none := by
  simp [read, empty]

theorem read_write {n : Nat} (d : Directory n) (i j : Fin n) (v : Nat) :
    read (write d i v) j = if i = j then some v else read d j := by
  by_cases h : i = j
  · subst j; simp [write, read]
  · have hn : i.val ≠ j.val := fun he => h (Fin.ext he)
    simp only [write, read, if_neg h]
    exact Array.getElem_set_ne (by rw [d.size_ok]; exact i.isLt)
      (by rw [d.size_ok]; exact j.isLt) hn

def writeOption {n : Nat} (d : Directory n) (i : Option (Fin n)) (v : Nat) : Directory n :=
  match i with
  | none => d
  | some k => write d k v

theorem read_writeOption {n : Nat} (d : Directory n) (i : Option (Fin n))
    (j : Fin n) (v : Nat) :
    read (writeOption d i v) j = if i = some j then some v else read d j := by
  cases i <;> simp [writeOption, read_write]

def scanTimed {X : Type} {n : Nat} (c : Prices) (key : X → Option (Fin n)) :
    Directory n → Nat → List X → Directory n × Nat
  | d, _, [] => (d, 1)
  | d, base, x :: xs =>
      let next := writeOption d (key x) base
      let r := scanTimed c key next (base + 1) xs
      (r.1, r.2 + scanUnit c)

theorem scanTimed_cost {X : Type} {n : Nat} (c : Prices) (key : X → Option (Fin n))
    (d : Directory n) (base : Nat) (xs : List X) :
    (scanTimed c key d base xs).2 = 1 + scanUnit c * xs.length := by
  induction xs generalizing d base with
  | nil => simp [scanTimed]
  | cons x xs ih =>
      simp only [scanTimed, ih, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

theorem scanTimed_read_absent {X : Type} {n : Nat} (c : Prices) (key : X → Option (Fin n))
    (d : Directory n) (base : Nat) (xs : List X) (i : Fin n)
    (h : ∀ x ∈ xs, key x ≠ some i) :
    read (scanTimed c key d base xs).1 i = read d i := by
  induction xs generalizing d base with
  | nil => rfl
  | cons x xs ih =>
      have ht := ih (writeOption d (key x) base) (base + 1)
        (fun y hy => h y (by simp [hy]))
      change read (scanTimed c key (writeOption d (key x) base) (base + 1) xs).1 i = _
      rw [ht, read_writeOption, if_neg (h x (by simp))]

/-- A nonempty key determines its source value. With a no-duplicate input,
no later item can overwrite the position recorded for an earlier item. -/
def Reflects {X : Type} {n : Nat} (key : X → Option (Fin n)) : Prop :=
  ∀ x y i, key x = some i → key y = some i → x = y

theorem scanTimed_read_at {X : Type} {n : Nat} (c : Prices) (key : X → Option (Fin n))
    (hr : Reflects key) (d : Directory n) (base : Nat) (xs : List X) (hn : xs.Nodup)
    (j : Fin xs.length) (i : Fin n) (hk : key xs[j.val] = some i) :
    read (scanTimed c key d base xs).1 i = some (base + j.val) := by
  induction xs generalizing d base with
  | nil => exact Fin.elim0 j
  | cons x xs ih =>
      obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hn
      cases j using Fin.cases with
      | zero =>
          have hx : key x = some i := by simpa using hk
          have ha : ∀ y ∈ xs, key y ≠ some i := by
            intro y hy he
            have hxy := hr x y i hx he
            exact hnot (hxy.symm ▸ hy)
          change read (scanTimed c key (writeOption d (key x) base) (base + 1) xs).1 i = some (base + 0)
          rw [scanTimed_read_absent c key _ _ xs i ha, read_writeOption, if_pos hx]
          simp
      | succ j =>
          have hj : key xs[j.val] = some i := by simpa using hk
          have h := ih (writeOption d (key x) base) (base + 1) htail j hj
          simpa only [scanTimed, Fin.val_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

def prepareTimed {X : Type} (c : Prices) (n : Nat)
    (key : X → Option (Fin n)) (xs : List X) : Directory n × Nat :=
  let d := empty n
  let r := scanTimed c key d 0 xs
  (r.1, 2 + c.initCell * n + r.2)

theorem prepareTimed_cost {X : Type} (c : Prices) (n : Nat)
    (key : X → Option (Fin n)) (xs : List X) :
    (prepareTimed c n key xs).2 = 3 + c.initCell * n + scanUnit c * xs.length := by
  simp only [prepareTimed, scanTimed_cost]
  omega

theorem prepareTimed_read_at {X : Type} (c : Prices) (n : Nat)
    (key : X → Option (Fin n)) (hr : Reflects key) (xs : List X) (hn : xs.Nodup)
    (j : Fin xs.length) (i : Fin n) (hk : key xs[j.val] = some i) :
    read (prepareTimed c n key xs).1 i = some j.val := by
  simpa only [prepareTimed, Nat.zero_add] using
    scanTimed_read_at c key hr (empty n) 0 xs hn j i hk

theorem prepareTimed_read_absent {X : Type} (c : Prices) (n : Nat)
    (key : X → Option (Fin n)) (xs : List X) (i : Fin n)
    (h : ∀ x ∈ xs, key x ≠ some i) :
    read (prepareTimed c n key xs).1 i = none := by
  change read (scanTimed c key (empty n) 0 xs).1 i = none
  rw [scanTimed_read_absent c key _ _ xs i h, read_empty]

end Path2.PositionDirectory
