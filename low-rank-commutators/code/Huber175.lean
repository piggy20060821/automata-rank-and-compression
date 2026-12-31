/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import After174
public import Frame123

/-!
# A linear cost for a nonzero rational residual near the Huber centre
-/

@[expose] public section

noncomputable section

namespace Cerny175.Grid

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny149
open scoped Classical

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {P X : Finset Q} {y : Q} {p u v w z : List A} {S : Finset (List A)} {k : ℕ}
    {τ t x b L d γ : ℝ} {f g : Q → ℝ}

/-- Slope clamped to the interval [-1,1]. -/
def clipSlope (τ x : ℝ) := max (-1) (min 1 (x/τ))

/-- Huber error at threshold τ as the supporting affine value. -/
def huber (τ x : ℝ) := clipSlope τ x * x - τ * clipSlope τ x ^ 2 / 2

/-- Difference from the tangent at x. -/
def rem (τ x t : ℝ) := huber τ t - huber τ x - clipSlope τ x * (t - x)

theorem slope_range (τ x : ℝ) : -1 ≤ clipSlope τ x ∧ clipSlope τ x ≤ 1 :=
  ⟨le_max_left ..,max_le (by norm_num) (min_le_left ..)⟩

theorem support (p : 0 < τ) (l : -1 ≤ b) (u : b ≤ 1) (x : ℝ) :
    b*x - τ*b^2/2 ≤ huber τ x := by
  have a : (b-clipSlope τ x) * (x-τ*clipSlope τ x) ≤ 0 := by
    rcases le_total (x/τ) (-1) with lo|hi
    · have e : clipSlope τ x = -1 := max_eq_left ((min_le_right ..).trans lo)
      rw [e]
      apply mul_nonpos_of_nonneg_of_nonpos (by linarith)
      linarith [(div_le_iff₀ p).mp lo]
    rcases le_total 1 (x/τ) with hi'|lo'
    · have e : clipSlope τ x = 1 := by simp [clipSlope,min_eq_left hi']
      rw [e]
      apply mul_nonpos_of_nonpos_of_nonneg (by linarith)
      linarith [(le_div_iff₀ p).mp hi']
    have e : clipSlope τ x = x/τ := by rw [clipSlope,min_eq_right lo',max_eq_right hi]
    rw [e,mul_div_cancel₀ _ p.ne',sub_self,mul_zero]
  unfold huber
  linarith only [a,mul_nonneg p.le (sq_nonneg (b-clipSlope τ x))]

theorem huber_pos (p : 0 < τ) (x : ℝ) : 0 ≤ huber τ x := by
  simpa using support (b := 0) p (by norm_num) (by norm_num) x

theorem huber_le (p : 0 < τ) (x : ℝ) : huber τ x ≤ |x| := by
  obtain ⟨l,u⟩ := slope_range τ x
  unfold huber
  have q := mul_nonneg p.le (sq_nonneg (clipSlope τ x))
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
    linarith only [q,mul_le_mul_of_nonneg_right u h]
  rw [abs_of_nonpos h]
  linarith only [q,mul_le_mul_of_nonpos_right l h]

theorem huber_large (p : 0 < τ) (a : τ/2 ≤ |x|) : τ/8 ≤ huber τ x := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h] at a
    linarith only [a,support (b := 1/2) p (by norm_num) (by norm_num) x]
  rw [abs_of_nonpos h] at a
  linarith only [a,support (b := -(1/2)) p (by norm_num) (by norm_num) x]

theorem rem_pos (p : 0 < τ) (x t : ℝ) : 0 ≤ rem τ x t := by
  have a := support p (slope_range τ x).1 (slope_range τ x).2 t
  rw [rem]
  unfold huber at *
  linarith only [a]

theorem rem_grid (p : 0 < τ) (a : |x| ≤ τ/2) (h : 2*τ ≤ |t|) :
    |t|/4 ≤ rem τ x t := by
  have l : -(1/2) ≤ clipSlope τ x := by
    refine le_max_of_le_right (le_min (by norm_num) ((le_div_iff₀ p).mpr ?_))
    linarith only [(abs_le.mp a).1]
  have u : clipSlope τ x ≤ 1/2 := by
    refine max_le (by norm_num) ((min_le_right ..).trans ((div_le_iff₀ p).mpr ?_))
    linarith only [(abs_le.mp a).2]
  have q := mul_nonneg p.le (sq_nonneg (clipSlope τ x))
  have eq : rem τ x t = huber τ t - clipSlope τ x*t + τ * clipSlope τ x^2/2 := by
    unfold rem huber
    ring
  rw [eq]
  rcases le_total 0 t with e|e
  · rw [abs_of_nonneg e] at h ⊢
    linarith only [h,q,mul_le_mul_of_nonneg_right u e,
      support (b := 1) p (by norm_num) (by norm_num) t]
  rw [abs_of_nonpos e] at h ⊢
  linarith only [h,q,mul_le_mul_of_nonpos_right l e,
    support (b := -1) p (by norm_num) (by norm_num) t]

end Cerny175.Grid
