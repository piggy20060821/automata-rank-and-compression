/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Envelope124

/-!
# Two distinct readings pay for a whole positive coordinate without rounding the prior
-/

@[expose] public section

noncomputable section

namespace Cerny124

open Finset Cerny104 Cerny105 Cerny123

variable {Q A : Type*} [Fintype Q] [DecidableEq Q]
    {δ : A → Q → Q} {x y z : Q} {u v w : List A}
    {f g d : Q → ℝ} {a b c h k L M R t s : ℝ}

/-- Lower support to the right of the test value. -/
theorem right_pay (h1 : h ≤ 1) (a b : ℝ) :
    2*h*shade a*(b-a) - (h*shade a)^2 ≤ gap a b := by
  rcases le_total b 1 with l|l
  · apply le_trans _ (gap_bounds a b).1
    rw [shade_low l]
    rcases le_total a 1 with q|q
    · rw [shade_low q]
      linarith [sq_nonneg (b-a-h*(1-a))]
    rw [shade_high q]
    simp only [mul_zero, zero_mul, zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero]
    exact sq_nonneg _
  rcases le_total a 1 with q|q
  · unfold gap reward
    rw [shade_low q,shade_high l]
    have z := mul_nonneg (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr q))
      (sub_nonneg.mpr l)
    linarith [sq_nonneg ((1-h)*(1-a))]
  rw [shade_high q]
  simpa only [mul_zero,zero_mul, zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero]
    using gap_nn a b

theorem left_pay (h0 : 0 ≤ h) (a b : ℝ) :
    2*h*shade a*(a-b) - (h*shade a)^2 ≤ gap a b := by
  by_cases l : b ≤ a
  · apply le_trans _ (gap_bounds a b).1
    rcases le_total a 1 with q|q
    · rw [shade_low q,shade_low (l.trans q)]
      linarith [sq_nonneg (a-b-h*(1-a))]
    rw [shade_high q]
    simp only [mul_zero, zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero]
    exact sq_nonneg _
  have z := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h0)
      (show 0 ≤ shade a from le_max_right _ _)) (sub_nonpos.mpr (not_le.mp l).le)
  linarith [sq_nonneg (h*shade a),gap_nn a b]

theorem pay_two (h0 : 0 ≤ h) (h1 : h ≤ 1) (d : h ≤ b-c) (a : ℝ) :
    2*h^2 * (shade a*a) ≤ gap a b + gap a c := by
  have z := mul_le_mul_of_nonneg_left d (mul_nonneg h0
    (show 0 ≤ shade a from le_max_right _ _))
  have q : shade a * (shade a + a - 1) = 0 := by
    rcases le_total a 1 with e|e
    · rw [shade_low e]; ring
    rw [shade_high e,zero_mul]
  linarith [right_pay h1 a b, left_pay h0 a c, congrArg (fun x : ℝ ↦ h^2*x) q]

variable {S : Finset (List A)}

/-- A simultaneous lower bound on the range of the observed masses. -/
def Varies (δ : A → Q → Q) (f : Q → ℝ) (S : Finset (List A)) (h : ℝ) : Prop :=
  ∀ w, ∀ x ∈ mobile δ w, 0 < act δ w f x →
    ∃ u ∈ S, ∃ v ∈ S, h ≤ act δ (u++w) f x - act δ (v++w) f x

theorem Varies.pay (J : Varies δ f S h) (nn : 0 ≤ f) (h0 : 0 < h)
    (h1 : h ≤ 1) (w : List A) :
    2*h^2 * gain δ f w ≤ ∑ u ∈ S, waste δ f w u := by
  classical
  simp only [gain,waste,mul_sum]
  rw [sum_comm (s:=S)]
  apply sum_le_sum
  intro x m
  rcases (show 0 ≤ act δ w f x from act_nonneg δ w nn x).eq_or_lt with e|p
  · rw [← e,mul_zero,mul_zero]
    exact sum_nonneg fun _ _ ↦ gap_nn ..
  obtain ⟨u,hu,v,hv,d⟩ := J w x m p
  have ne : u ≠ v := by rintro rfl; linarith
  have l := pay_two h0.le h1 d (act δ w f x)
  let F (z : List A) := gap (act δ w f x) (act δ (z++w) f x)
  have y : ({u,v} : Finset (List A)) ⊆ S := by
    intro j l
    simp only [mem_insert,mem_singleton] at l
    rcases l with rfl|rfl
    · exact hu
    exact hv
  have z := sum_le_sum_of_subset_of_nonneg (f:=F) y (fun _ _ _ ↦ gap_nn ..)
  rw [sum_pair ne] at z
  exact l.trans z

end Cerny124
