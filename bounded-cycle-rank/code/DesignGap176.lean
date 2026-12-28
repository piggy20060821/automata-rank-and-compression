/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import DesignLaw176

/-!
# The price of detection when the test can change at each output
-/

@[expose] public section

noncomputable section

namespace Cerny176.Design

open Finset Cerny104 Cerny105 Cerny123 Cerny124
open scoped Classical

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y : Q} {u v w z : List A} {S : Finset (List A)} {p : List A → ℝ} {L : ℕ}
    {a b c h k n t R : ℝ} {f g : Q → ℝ}

theorem capped_gap (a0 : 0 ≤ a) (big : 1 ≤ R) (l : |b - a| ≤ R) :
    shade a * (b - a)^2 ≤ R * gap a b := by
  have pay := gap_nn a b
  rcases le_total a 1 with ha | ha
  · rw [shade_low ha]
    rcases le_total b 1 with hb | hb
    · have e : gap a b = (b - a)^2 := by
        rw [gap, reward_low ha, shade_low ha, reward_low hb]
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have le : b - a ≤ R := (le_abs_self _).trans l
    have cost : (1 - a) * (b - a) ≤ gap a b := by
      rw [gap, reward_low ha, shade_low ha, reward_high hb]
      linarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
    calc
      _ = (b - a) * ((1 - a) * (b - a)) := by ring
      _ ≤ _ := mul_le_mul le cost
        (mul_nonneg (sub_nonneg.mpr ha) (by linarith)) (by linarith)
  rw [shade_high ha, zero_mul]
  exact mul_nonneg (by linarith) pay

theorem scale_gap (h0 : 0 ≤ h) (h1 : h ≤ 1) (detected : h ≤ 2 * t) :
    max 1 t * h^2 ≤ 4 * t^2 := by
  rcases le_total t 1 with ht | ht
  · rw [max_eq_left ht, one_mul]
    linarith [pow_le_pow_left₀ h0 detected 2]
  rw [max_eq_right ht]
  have q : h^2 ≤ 1 := by simpa using pow_le_pow_left₀ h0 h1 2
  linarith [mul_le_mul_of_nonneg_left q (show 0 ≤ t by linarith),
    mul_le_mul_of_nonneg_left ht (show 0 ≤ t by linarith)]

theorem observation {I : Type*} {S : Finset I} {p b : I → ℝ}
    (hp : ∀ i ∈ S, 0 ≤ p i) (nn : 0 ≤ n) (a0 : 0 ≤ a) (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (law : ∀ i ∈ S, (b i - a)^2 ≤ 2*n * ∑ j ∈ S, p j * (b j - a)^2)
    (test : ∃ i ∈ S, ∃ j ∈ S, h ≤ b i - b j) :
    h^2 * (shade a * a) ≤ 8*n * ∑ j ∈ S, p j * gap a (b j) := by
  obtain ⟨i, hi, j, hj, diff⟩ := test
  obtain ⟨m, hm, large⟩ := S.exists_max_image (fun x ↦ |b x - a|) ⟨i, hi⟩
  let t := |b m - a|
  have size : h ≤ 2 * t := by
    have left : b i - a ≤ t := (abs_le.mp (large i hi)).2
    have right : -t ≤ b j - a := (abs_le.mp (large j hj)).1
    linarith
  have shade0 : 0 ≤ shade a := le_max_right _ _
  have asa : shade a * a ≤ shade a := by
    rcases le_total a 1 with ha | ha
    · exact mul_le_of_le_one_right shade0 ha
    simp [shade_high ha]
  have bound : shade a * (∑ j ∈ S, p j * (b j - a)^2) ≤
      max 1 t * (∑ j ∈ S, p j * gap a (b j)) := by
    rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro u hu
    rw [mul_left_comm (shade a), mul_left_comm (max 1 t)]
    exact mul_le_mul_of_nonneg_left
      (capped_gap a0 (le_max_left _ _) ((large u hu).trans (le_max_right 1 t))) (hp u hu)
  have paid : t^2 ≤ 2*n * ∑ j ∈ S, p j * (b j - a)^2 := by
    rw [show t = |b m - a| from rfl, sq_abs]
    exact law m hm
  have pos : 0 < max 1 t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  apply le_of_mul_le_mul_left _ pos
  calc
    _ ≤ max 1 t * h^2 * shade a := by
      rw [← mul_assoc]
      gcongr
    _ ≤ 4 * t^2 * shade a := mul_le_mul_of_nonneg_right (scale_gap h0 h1 size) shade0
    _ ≤ 4 * (2*n * ∑ j ∈ S, p j * (b j - a)^2) * shade a := by gcongr
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left bound nn]

#print axioms observation

end Cerny176.Design
