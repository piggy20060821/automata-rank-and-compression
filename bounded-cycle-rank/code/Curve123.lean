/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Reach105
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# A bounded reward, its supporting line and its exact quadratic remainder
-/

@[expose] public section

noncomputable section

namespace Cerny123

open Finset Cerny104 Cerny105

variable {a b c h k : ℝ}

def shade (z : ℝ) := max (1-z) 0
def reward (z : ℝ) := 1 - (shade z)^2
def gap (a b : ℝ) := reward a + 2 * shade a * (b - a) - reward b

@[simp] theorem reward_zero : reward 0 = 0 := by norm_num [reward,shade]
theorem shade_low (l : a ≤ 1) : shade a = 1-a :=
  max_eq_left (sub_nonneg.mpr l)
theorem shade_high (l : 1 ≤ a) : shade a = 0 :=
  max_eq_right (sub_nonpos.mpr l)
theorem reward_high (l : 1 ≤ a) : reward a = 1 := by simp [reward,shade_high l]
theorem reward_low (l : a ≤ 1) : reward a = 2*a - a^2 := by
  rw [reward, shade_low l]
  ring

theorem reward_le (a : ℝ) : reward a ≤ 2*a := by
  rcases le_total a 1 with l|l
  · rw [reward_low l]; linarith [sq_nonneg a]
  rw [reward_high l]; linarith

theorem gap_bounds (a b : ℝ) :
    (shade a - shade b)^2 ≤ gap a b ∧ gap a b ≤ (a - b)^2 := by
  unfold gap reward
  rcases le_total a 1 with ha|ha <;> rcases le_total b 1 with hb|hb
  · rw [shade_low ha,shade_low hb]
    constructor <;> linarith
  · rw [shade_low ha,shade_high hb]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
    nlinarith [sq_nonneg (b-1)]
  · rw [shade_high ha,shade_low hb]
    constructor
    · linarith
    nlinarith [sq_nonneg (a-1), mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr ha)]
  rw [shade_high ha,shade_high hb]
  constructor <;> linarith [sq_nonneg (a-b)]

theorem gap_nn (a b : ℝ) : 0 ≤ gap a b :=
  (sq_nonneg _).trans (gap_bounds a b).1

theorem lower_tangent (a d t : ℝ) :
    reward a + t * (2 * shade a * d) - t^2 * d^2 ≤ reward (a + t*d) := by
  have h := (gap_bounds a (a+t*d)).2
  unfold gap at h
  linarith

theorem shade_product (a : ℝ) : 4 * shade a * a ≤ 1 := by
  rcases le_total a 1 with h|h
  · rw [shade_low h]; nlinarith [sq_nonneg (2*a-1)]
  simp [shade_high h]

theorem step_gap (lo : a < 1) (l : h ≤ 1-a) (diff : h ≤ |b-a|) (pos : 0 ≤ h) :
    h^2 ≤ gap a b := by
  apply le_trans _ (gap_bounds a b).1
  rw [shade_low lo.le]
  rcases le_total b 1 with p|p
  · rw [shade_low p]
    convert pow_le_pow_left₀ pos diff 2 using 1
    rw [sq_abs]
    ring
  rw [shade_high p,sub_zero]
  exact pow_le_pow_left₀ pos l 2

theorem step_pay (lo : a < 1) (l : h ≤ 1-a) (diff : h ≤ |b-a|) (pos : 0 ≤ h) :
    4*h^2 * (shade a * a) ≤ gap a b := by
  have s := step_gap lo l diff pos
  nlinarith [mul_le_mul_of_nonneg_left (shade_product a) (sq_nonneg h)]

theorem reward_nn (p : 0 ≤ a) : 0 ≤ reward a := by
  rcases le_total a 1 with h|h
  · rw [reward_low h]
    nlinarith
  rw [reward_high h]
  exact zero_le_one

end Cerny123
