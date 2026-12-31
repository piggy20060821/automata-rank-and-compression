/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MarkSettings179

/-!
# Application of the parameter certificate at every sufficiently large order
-/

@[expose] public section

noncomputable section

namespace Cerny179.Mark

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w p z : List A} {P : Finset Q} {f g : Q → ℝ} {S : Finset (List A)} {π : List A → ℝ}
    {c x d b r g₀ a k κ s B D E L M V γ ε τ ρ : ℝ} {j n l m H : ℕ}

variable {T σ e F J N : ℝ}

theorem Setting (z : Setup M F B T σ τ ρ ε) (a : Threshold M F B T τ ρ ε J)
    (bp : 0 < B) (nj : J ≤ N) :
    Scale N σ τ ρ ε (Real.sqrt (B/N)) (T/N) := by
  have no := a.unit.trans nj
  have np : 0 < N := zero_lt_one.trans_le no
  have tp := z.tp
  have rp := z.rp
  have ap := z.ap
  have ep := z.ep
  have near := (div_le_iff₀ np).mpr (show B ≤ ε^2*N by
    linarith only [a.scalar,mul_le_mul_of_nonneg_right nj (sq_nonneg ε)])
  have low := (div_le_iff₀ np).mpr (show T ≤ ε^2*N by
    linarith only [a.ref,mul_le_mul_of_nonneg_right nj (sq_nonneg ε)])
  have ref := low.trans (pow_le_pow_left₀ ep.le
    (show ε ≤ ρ^2/8 by linarith only [z.ready]) 2)
  refine ⟨z.sp,ap,rp,by positivity,by positivity,?_,z.range,z.low,
    a.cap.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right nj
      (by positivity)) (by positivity)),z.dose,z.ready,?_,ref,?_⟩
  · exact (Real.sqrt_le_iff.mpr ⟨ep.le,near⟩)
  · rw [Real.sq_sqrt (by positivity),← mul_div_assoc]
    exact div_le_div_of_nonneg_right z.first np.le
  rw [← mul_div_assoc]
  apply (div_le_iff₀ np).mpr
  linarith only [mul_le_mul_of_nonneg_right z.affine np.le,
    mul_le_mul_of_nonneg_right no (mul_pos ap tp).le]

theorem Threshold.cost (z : Threshold M F B T τ ρ ε J) (nj : J ≤ N)
    (time : J*L ≤ N^3) (h : 0 ≤ L) :
    J*(L+N^2) ≤ 2*N^3 ∧ 5*(F*N) ≤ L + N^2 := by
    have np : 0 ≤ N := zero_le_one.trans (z.unit.trans nj)
    constructor
    · linarith only [time,mul_le_mul_of_nonneg_right nj (sq_nonneg N)]
    linarith only [h,mul_le_mul_of_nonneg_right (z.horizon.trans nj) np]

#print axioms Setting

end Cerny179.Mark
