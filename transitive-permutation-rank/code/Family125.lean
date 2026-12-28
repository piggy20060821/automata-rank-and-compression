/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Transfer124

/-!
# Testing an arbitrary indexed family of legal prefixes
-/

@[expose] public section

noncomputable section

namespace Cerny125

open Finset Cerny104 Cerny105 Cerny123 Cerny124 Cerny110

variable {Q A : Type*} [Fintype Q] [DecidableEq Q]
    {δ : A → Q → Q} {x y z : Q} {u v w : List A}
    {f g d : Q → ℝ} {a b c h k L M R t s : ℝ}

variable {I : Type*}

theorem experiments (P : Peak δ k c f t) (k0 : 0 ≤ k)
    (S : Finset I) (U : I → List A) (p : I → ℝ)
    (hp : ∀ i ∈ S, 0 ≤ p i) (h : ℝ) :
    ∃ w, score δ k c f w = t ∧
      (∑ i ∈ S, p i * waste δ f w (U i)) + 2*h*c*mass f ≤
      k * (∑ i ∈ S, p i * (U i).length) + 2*h*gain δ f w := by
  let d := -h • f + ∑ i ∈ S, p i • (act δ (U i) f - f)
  have feasible (x : Q) (z : f x = 0) : 0 ≤ d x := by
    simp only [d,Pi.add_apply,Pi.smul_apply,smul_eq_mul,z,mul_zero,zero_add,
      sum_apply,Pi.sub_apply,sub_zero]
    exact sum_nonneg fun i l ↦ mul_nonneg (hp i l) (act_nonneg δ _ P.nn x)
  obtain ⟨w,e,r⟩ := P.reply k0 feasible
  refine ⟨w,e,?_⟩
  unfold d at r
  rw [slope_add,slope_sum,slope_smul,slope_self] at r
  have one : ∀ i ∈ S, p i * waste δ f w (U i) - k * (p i * (U i).length) ≤
      slope δ c f (p i • (act δ (U i) f - f)) w := by
    intro i l
    rw [slope_smul]
    apply le_trans _ (mul_le_mul_of_nonneg_left (slope_trial δ k c P.nn w (U i)) (hp _ l))
    rw [e]
    linarith [mul_le_mul_of_nonneg_left (P.low (U i++w)) (hp i l)]
  have comb := sum_le_sum one
  rw [sum_sub_distrib,← mul_sum] at comb
  linarith

end Cerny125
