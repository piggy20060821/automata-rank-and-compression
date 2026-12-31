/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Tick202
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Tactic.Abel

/-!
# A column register with a moving pointer and a spare bit
-/

@[expose] public section

noncomputable section

namespace Cerny202.Copies

open Finset
open scoped Classical

/-- A readout just after taking a gate preimage. All indices increase
in the direction opposite to the clock on the underlying states. -/
structure Board (m : ℕ) where
  p : Fin m
  X : Finset (Fin m)
  w : Prop

namespace Board
variable {m : ℕ} (B : Board m)

/-- The spare counts at its own column, even when the main register is empty there. -/
def support : Finset (Fin m) := if B.w then insert B.p B.X else B.X

@[simp] theorem mem {x : Fin m} :
    x ∈ B.support ↔ x ∈ B.X ∨ (x = B.p ∧ B.w) := by
  by_cases h : B.w <;> simp [support,h,or_comm]

variable [NeZero m]
open scoped Fin.NatCast

/-- The location of the next write. -/
def ptr (k : ℕ) : Fin m := B.p - (k : Fin m)

/-- Read from the spare on a whole number of small turns. -/
def read (k : ℕ) : Prop := if k % (m-1) = 0 then B.w else
  B.ptr k - ((k / (m-1) : ℕ) : Fin m) ∈ B.X

/-- A gap of k clocks followed by one write. -/
def next (k : ℕ) : Board m :=
  ⟨B.ptr k, if B.read k then insert (B.ptr k) B.X else B.X.erase (B.ptr k),
    B.ptr k ∈ B.X⟩

@[simp] theorem next_p (k : ℕ) : (B.next k).p = B.ptr k := rfl
@[simp] theorem next_w (k : ℕ) : (B.next k).w ↔ B.ptr k ∈ B.X := Iff.rfl

theorem next_bit {k : ℕ} {x : Fin m} :
    x ∈ (B.next k).X ↔ if x = B.ptr k then B.read k else x ∈ B.X := by
  by_cases h : B.read k <;> by_cases e : x = B.ptr k <;> simp [next,h,e]

theorem next_mem {k : ℕ} {x : Fin m} :
    x ∈ (B.next k).support ↔ x ∈ B.X ∨ (x = B.ptr k ∧ B.read k) := by
  rw [mem,next_bit,next_p,next_w]
  split <;> grind

theorem next_subset (k : ℕ) :
    (B.next k).support ⊆ insert (B.ptr k) B.support := by
  intro x hx
  rw [next_mem] at hx
  rw [mem_insert,mem]
  tauto

theorem next_bound (k : ℕ) : (B.next k).support.card ≤ B.support.card + 1 :=
  (card_le_card (B.next_subset k)).trans (card_insert_le _ _)

theorem castSum (i j : ℕ) : ((i+j : ℕ) : Fin m) = (i : Fin m) + (j : Fin m) := by
  apply Fin.ext
  rw [Fin.val_add,Fin.val_natCast,Fin.val_natCast,Fin.val_natCast,← Nat.add_mod]

theorem source_eq (k : ℕ) :
    B.ptr k - ((k / (m-1) : ℕ) : Fin m) =
      B.p - ((k % (m-1) : ℕ) : Fin m) := by
  have h : 1 ≤ m := NeZero.pos m
  have e : k + k / (m-1) = m*(k / (m-1)) + k % (m-1) := by
    have r := Nat.div_add_mod k (m-1)
    have b := Nat.succ_mul (m-1) (k / (m-1))
    rw [Nat.succ_eq_add_one,Nat.sub_add_cancel h] at b
    omega
  have z : ((k+k/(m-1) : ℕ) : Fin m) = ((k%(m-1) : ℕ) : Fin m) := by
    apply Fin.ext
    rw [Fin.val_natCast,e,Nat.mul_add_mod,Fin.val_natCast]
  rw [castSum] at z
  rw [ptr,sub_sub, z]

theorem source_mem {k : ℕ} (h : B.read k) :
    B.ptr k - ((k / (m-1) : ℕ) : Fin m) ∈ B.support := by
  rw [mem]
  unfold read at h
  split at h
  · rename_i hz
    right
    refine ⟨?_,h⟩
    rw [source_eq,hz,Fin.natCast_zero,sub_zero]
  exact Or.inl h

theorem new_of_growth {k : ℕ} (h : B.support.card < (B.next k).support.card) :
    B.ptr k ∉ B.support ∧ B.read k := by
  by_contra bad
  apply Nat.not_le.mpr h
  apply card_le_card
  intro x hx
  rcases (B.next_mem.mp hx) with hx|⟨rfl,hz⟩
  · exact (B.mem).mpr (Or.inl hx)
  by_contra old
  exact bad ⟨old,hz⟩

theorem swap_growth {k : ℕ} (h : B.support.card < (B.next k).support.card)
    (hz : k % (m-1) = 0) : B.w ∧ B.p ∈ B.X := by
  have r := (B.new_of_growth h).2
  rw [read,ite_eq_left hz] at r
  refine ⟨r,?_⟩
  by_contra out
  have le : (B.next k).support ⊆ insert (B.ptr k) B.X := by
    intro x hx
    rw [next_mem] at hx
    rw [mem_insert]
    tauto
  rw [support,ite_eq_left r,card_insert_of_notMem out] at h
  exact absurd ((card_le_card le).trans (card_insert_le _ _)) (Nat.not_le.mpr h)

theorem positive {k : ℕ} (h : B.support.card < (B.next k).support.card) :
    0 < k / (m-1) := by
  obtain ⟨out,rd⟩ := B.new_of_growth h
  have hit := B.source_mem rd
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz,Fin.natCast_zero,sub_zero] at hit
  exact out hit

#print axioms positive
end Board

end Cerny202.Copies
