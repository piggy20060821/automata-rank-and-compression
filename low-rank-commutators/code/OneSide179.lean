/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RepeatPrice179

/-!
# Ternary compatibility with a single marker forces every large opposing atom to match
-/

@[expose] public section

noncomputable section

namespace Cerny179.Priced

open Finset
open scoped Classical

open Cerny104 Cerny105 Cerny110 Cerny123 Cerny124

open Cerny177 Cerny177.Waves
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y z i j : Q} {b : A} {u v w t p : List A} {B : Finset Q}
    {x β r e : ℝ} {f g : Q → ℝ} {K L H M n h : ℕ} {T ε : ℝ} {P : Finset ℕ}

open Function

variable {D : Q → ℝ} {S U V : Finset Q} {m d : ℕ} {F : (Q → ℝ) → Prop}

variable {Λ Y : Finset ℝ} {ρ η X C : ℝ} {g' : Q → ℝ}

def onSide (B : Finset Q) (D : Q → ℝ) :=
  (∀ z ∈ B, 0 ≤ D z) ∨ (∀ z ∈ B, D z ≤ 0)

def sideCost (g : Q → ℝ) (B : Finset Q) (i : Q) (D : Q → ℝ) :=
  |D i + ∑ z ∈ B, g z*D z|

omit [Fintype Q] [DecidableEq Q] in
theorem strong_side (same : onSide B D)
    (signal : D i = 0) (bound : sideCost g B i D ≤ e) :
    (∑ z ∈ B, g z*|D z|) ≤ e := by
  rw [sideCost,signal,zero_add] at bound
  rcases same with all|all
  · have eq := sum_congr (s₁:=B) (s₂:=B) rfl
      (fun z hz ↦ congrArg (g z * ·) (abs_of_nonneg (all z hz)))
    exact eq.trans_le (abs_le.mp bound).2
  have eq := sum_congr (s₁:=B) (s₂:=B) rfl
      (fun z hz ↦ congrArg (g z * ·) (abs_of_nonpos (all z hz)))
  rw [eq]
  simp only [mul_neg,sum_neg_distrib]
  exact neg_le.mp (abs_le.mp bound).1

omit [Fintype Q] [DecidableEq Q] in
theorem one_side (nn : 0 ≤ g) (pe : 0 ≤ e) (cap : ∑ z ∈ B, g z ≤ 1+e)
    (sg : Signed D) (same : onSide B D) (bound : sideCost g B i D ≤ e)
    (mem : j ∈ B) (large : 2*e < g j) : D i + D j = 0 := by
  by_contra bad
  by_cases zero : D i = 0
  · have nz : |D j| = 1 := by
      rcases sg j with h|h|h
      · exact (bad (by rw [zero,h,zero_add])).elim
      · norm_num [h]
      norm_num [h]
    have h := strong_side same zero bound
    have low := (single_le_sum (s:=B) (f:=fun x ↦ g x * |D x|)
      (fun x _ ↦ mul_nonneg (nn x) (abs_nonneg _)) mem).trans h
    rw [nz,mul_one] at low
    linarith only [low,large,pe]
  have sign := (sg i).resolve_left zero
  let F (x : Q) := g x + D i * (g x*D x)
  have pos (x : Q) (_ : x ∈ B) : 0 ≤ F x := by
    unfold F
    have n : 0 ≤ g x := nn x
    rcases sign with q|q <;> rcases sg x with h|h|h <;> rw [q,h] <;> linarith only [n]
  have atj : g j ≤ F j := by
    unfold F
    have n : 0 ≤ g j := nn j
    rcases sign with q|q <;> rcases sg j with h|h|h <;> rw [q,h] at bad ⊢ <;>
      norm_num at bad <;> linarith only [n]
  have low := atj.trans (single_le_sum pos mem)
  simp only [F,sum_add_distrib,← mul_sum] at low
  rw [sideCost,abs_le] at bound
  rcases sign with q|q <;> rw [q] at bound low <;>
    linarith only [bound.1,bound.2,low,large,cap]

omit [Fintype Q] [DecidableEq Q] in
theorem side_start (nn : 0 ≤ g) (sg : Signed D)
    (signal : D i ≠ 0) (bound : sideCost g B i D ≤ e) :
    1-e ≤ ∑ z ∈ B.filter (fun z ↦ D z ≠ 0), g z := by
  have h : |D i| = 1 := by rcases (sg i).resolve_left signal with m|m <;> norm_num [m]
  have q : |∑ z ∈ B, g z*D z| ≤ ∑ z ∈ B.filter (fun z ↦ D z ≠ 0), g z := by
    rw [sum_filter]
    apply (abs_sum_le_sum_abs ..).trans
    refine sum_le_sum fun z _ ↦ ?_
    rw [abs_mul,abs_of_nonneg (nn z)]
    rcases sg z with m|m|m <;> norm_num [m]
  rw [sideCost] at bound
  have t := abs_sub (D i+∑ z ∈ B, g z*D z) (∑ z ∈ B, g z*D z)
  rw [add_sub_cancel_right,h] at t
  linarith only [t,q,bound]

#print axioms one_side
#print axioms side_start

end Cerny179.Priced
