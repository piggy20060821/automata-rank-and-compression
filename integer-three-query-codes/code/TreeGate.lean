/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic

/-!
# The sixteen-leaf test for three-way partitions

All finite checks are by reduction. Bits are indexed from the least significant end.
-/

@[expose] public section

namespace ThreeRead.TreeGate

abbrev Leaf := Fin 16
abbrev Slot := Fin 3

def colour : Leaf → Slot := ![0,1,0,2,0,1,0,2,0,0,1,2,0,2,0,1]

def mark : Leaf → Fin 2 := ![0,0,0,0,0,1,1,1,0,1,1,1,0,1,1,1]

def perm : Slot → Leaf → Leaf := ![id,
  ![14,15,12,13,8,9,11,10,2,3,0,1,4,5,7,6],
  ![0,1,2,3,6,7,5,4,14,15,13,12,8,9,10,11]]

def rev : Slot → Leaf → Leaf := ![id,
  ![10,11,8,9,12,13,15,14,4,5,7,6,2,3,0,1],
  ![0,1,2,3,7,6,4,5,12,13,14,15,11,10,8,9]]

theorem invs : ∀ (t : Slot) (x : Leaf),
    rev t (perm t x) = x ∧ perm t (rev t x) = x := by decide

theorem identity : ∀ (t : Slot) (x : Leaf),
    ((colour (perm t x)).val + t.val * (mark x).val) % 3 = (colour x).val := by decide

theorem noncommute : perm 1 (perm 2 0) ≠ perm 2 (perm 1 0) := by decide

def digit (x : Leaf) (b : Fin 4) : ℕ := (x.val / 2^b.val) % 2

def above (x : Leaf) (b : Fin 4) : ℕ := x.val / 2^(b.val + 1)

def headLeaf (s : ℕ) (b : Fin 4) : Leaf :=
  ⟨(s * 2^(b.val + 1)) % 16, Nat.mod_lt _ (by decide)⟩

def change (f : Leaf → Leaf) (x : Leaf) (b : Fin 4) : ℕ :=
  (digit (f x) b + digit x b) % 2

set_option maxHeartbeats 800000 in
theorem rev_prefix : ∀ (t : Slot) (x : Leaf) (b : Fin 4),
    change (rev t) x b = change (rev t) (headLeaf (above x b) b) b := by decide

theorem triangular (t : Slot) (x y : Leaf) (b : Fin 4) (h : above x b = above y b) :
    change (rev t) x b = change (rev t) y b := by
  rw [rev_prefix t x b, rev_prefix t y b, h]

def hit (x : Leaf) (y t : Slot) : ℕ :=
  if (y.val + (colour (perm t x)).val) % 3 = (2 * t.val) % 3 then 1 else 0

def openAt (a b : Bool) (x : Leaf) (y t : Slot) : ℕ :=
  hit (if a then rev t x else x) (if b then y + t else y) t

def hits (a b : Bool) (x : Leaf) (y : Slot) : ℕ :=
  openAt a b x y 0 + openAt a b x y 1 + openAt a b x y 2

def missing (x : Leaf) (y : Slot) : Prop :=
  mark x = 1 ∧ (y.val + (colour x).val) % 3 ≠ 0

instance (x : Leaf) (y : Slot) : Decidable (missing x y) := by
  unfold missing
  infer_instance

set_option maxHeartbeats 800000 in
theorem all_controls : ∀ (a b : Bool) (x : Leaf) (y : Slot),
    hits a b x y =
      if a || b then 1 else if missing x y then 0 else if mark x = 1 then 3 else 1 := by
  decide

def frequency (r : ℕ) : ℕ :=
  ((List.finRange 16).map fun x ↦
    ((List.finRange 3).filter fun y ↦ hits false false x y == r).length).sum

set_option maxHeartbeats 800000 in
theorem frequencies :
    frequency 0 = 18 ∧ frequency 1 = 21 ∧ frequency 2 = 0 ∧ frequency 3 = 9 := by
  decide

/-- The generator has entries zero and one. -/
def entry (x : Leaf) (y t : Slot) : ℤ :=
  if t = 0 then 1 - (hit x y t : ℤ) else hit x y t

theorem binary : ∀ (x : Leaf) (y t : Slot), entry x y t = 0 ∨ entry x y t = 1 := by
  decide

def signed (a b : Bool) (x : Leaf) (y : Slot) : ℤ :=
  let G := fun t ↦ entry (if a then rev t x else x) (if b then y + t else y) t
  G 0 - G 1 - G 2

set_option maxHeartbeats 800000 in
theorem recover : ∀ (a b : Bool) (x : Leaf) (y : Slot),
    (a || b) = true ∨ missing x y →
    signed a b x y = if a || b then 0 else 1 := by
  decide

end ThreeRead.TreeGate
