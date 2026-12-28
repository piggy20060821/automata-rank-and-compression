/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Huber175

/-!
# A common mixture which pays one charge per missing output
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

variable {I : Type*} {T : Finset I} {Z : I → ℝ} {a : ℝ}

theorem sum_identity (blend :
    ((T.card : ℝ)*(b*τ)+4)*x = b*τ*(∑ i ∈ T, Z i) + 4*a) :
    b*τ*(∑ i ∈ T, huber τ (Z i)) + 4*huber τ a =
      ((T.card : ℝ)*(b*τ)+4)*huber τ x +
        b*τ*(∑ i ∈ T, rem τ x (Z i)) + 4*rem τ x a := by
  simp only [rem,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  linear_combination -clipSlope τ x * blend

/-- The premise on the column is only imposed when it is charged. -/
theorem single_charge (p : 0 < τ) (q : 0 < b) (small : 2*b*τ ≤ 1)
    (blend : ((T.card : ℝ)*(b*τ)+4)*x = b*τ*(∑ i ∈ T, Z i) + 4*a)
    (C : Prop) [Decidable C] (hit : C → ∃ i ∈ T, 1 ≤ b * |Z i|) :
    ((T.card : ℝ)*(b*τ)+2)*huber τ x + (if C then τ/4 else 0) ≤
      b*τ*(∑ i ∈ T, huber τ (Z i)) + 4*huber τ a := by
  have h₀ := huber_pos p x
  have h₁ := rem_pos p x a
  have h₂ : 0 ≤ b*τ*(∑ i ∈ T, rem τ x (Z i)) :=
    mul_nonneg (mul_pos q p).le (sum_nonneg fun i _ ↦ rem_pos p x _)
  rw [sum_identity blend]
  by_cases hc : C
  · rw [ite_eq_left hc]
    rcases le_total (τ/2) |x| with hx|hx
    · linarith only [h₁,h₂,huber_large p hx]
    obtain ⟨i,hi,large⟩ := hit hc
    have big : 2*τ ≤ |Z i| := by
      apply le_of_mul_le_mul_left _ q
      linarith only [small,large]
    have h₃ := (rem_grid p hx big).trans
      (single_le_sum (f := fun j ↦ rem τ x (Z j)) (fun j _ ↦ rem_pos p x _) hi)
    linarith only [h₀,h₁,mul_le_mul_of_nonneg_left h₃ (mul_pos q p).le,
      mul_le_mul_of_nonneg_left large p.le]
  rw [ite_eq_right hc]
  linarith only [h₀,h₁,h₂]

#print axioms single_charge

end Cerny175.Grid
