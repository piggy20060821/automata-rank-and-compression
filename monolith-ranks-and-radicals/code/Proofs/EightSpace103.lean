/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import EightRank103
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.LinearCombination

/-!
# The natural complex augmentation and physical transitions of the eight-state witness
-/

@[expose] public section

noncomputable section

namespace Cerny103

namespace Eight

open Finset

abbrev Row := Q → ℂ

def aug : Submodule ℂ Row where
  carrier := {v | ∑ x, v x = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change ∑ i, x i = 0 at hx
    change ∑ i, y i = 0 at hy
    simp [sum_add_distrib, hx, hy]
  smul_mem' r x hx := by
    change ∑ i, x i = 0 at hx
    simp [← mul_sum, hx]

def push (f : Q → Q) (v : Row) (y : Q) : ℂ :=
  ∑ x, if f x = y then v x else 0

def Invariant (W : Submodule ℂ Row) : Prop :=
  W ≤ aug ∧ ∀ c : Bool, ∀ v ∈ W, push (letter c) v ∈ W

private theorem push_total (f : Q → Q) (v : Row) : ∑ i, push f v i = ∑ i, v i := by
  unfold push
  rw [sum_comm]
  simp

theorem aug_invariant : Invariant aug := by
  refine ⟨le_rfl, ?_⟩
  intro c v hv
  change ∑ i, push (letter c) v i = 0
  rw [push_total]
  exact hv

def rotate (k : Q) (v : Row) : Row := fun i ↦ v (i - k)

theorem push_cycle (v : Row) : push cycle v = rotate 1 v := by
  ext i
  simp [push, cycle, rotate, ← eq_sub_iff_add_eq]

theorem rotate_mem {W} (hW : Invariant W) {v} (hv : v ∈ W) (k : Q) :
    rotate k v ∈ W := by
  have base : rotate 0 v ∈ W := by
    rw [show rotate 0 v = v by ext j; simp [rotate]]
    exact hv
  have step (i : Q) (h : rotate i v ∈ W) : rotate (i+1) v ∈ W := by
    have h' : push cycle (rotate i v) ∈ W := hW.2 false _ h
    rw [push_cycle] at h'
    rw [show rotate (i+1) v = rotate 1 (rotate i v) by ext j; simp [rotate, sub_sub, add_comm]]
    exact h'
  induction k using Fin.induction with
  | zero => exact base
  | succ j ih =>
      rw [show (j.succ : Q) = j.castSucc + 1 from (by clear ih; revert j; decide)]
      exact step _ ih

theorem fold_mem {W} (hW : Invariant W) {v} (hv : v ∈ W) : push fold v ∈ W :=
  hW.2 true v hv

def point (i : Q) : Row := fun j ↦ if i = j then 1 else 0

theorem rotate_point (i k : Q) : rotate k (point i) = point (i+k) := by
  ext j
  simp [rotate, point, eq_sub_iff_add_eq]

theorem rotate_sub (k : Q) (v w : Row) :
    rotate k (v-w) = rotate k v - rotate k w := rfl

theorem sum8 (v : Row) : ∑ i, v i =
    v 0 + (v 1 + (v 2 + (v 3 + (v 4 + (v 5 + (v 6 + v 7)))))) := by
  simp only [Q, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

theorem push_fold (v : Row) (i : Q) :
    push fold v i =
      if i = 0 then v 0 + v 1 + v 3
      else if i = 1 then v 2 + v 6
      else if i = 3 then v 4 + v 5 + v 7
      else 0 := by
  unfold push
  rw [sum8]
  fin_cases i <;> norm_num [fold] <;> ring

#print axioms aug_invariant
#print axioms push_fold
#print axioms rotate_mem

end Eight

end Cerny103
