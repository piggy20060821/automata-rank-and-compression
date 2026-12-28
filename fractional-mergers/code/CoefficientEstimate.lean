/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import FiniteGap

/-!
# One explicit bound covering the entire range of group sizes
-/

@[expose] public section

noncomputable section

namespace Cerny195
namespace Play

open Finset Cerny104 Cerny105
open scoped Classical

variable {k n : ℕ}

/-- The integral of the derivative over a terminal interval dominates
the length of that interval times the smallest derivative there. -/
theorem bernoulli_save (x : ℝ) (hx : 0 ≤ x) (xu : x ≤ 1) (j : ℕ) :
    j * (1-x) * x^j ≤ (1-x^j)*x := by
  induction j with
  | zero => simp
  | succ j ih =>
    have paid := mul_le_mul_of_nonneg_right ih hx
    rw [pow_succ,Nat.cast_add,Nat.cast_one]
    linarith only [paid, mul_nonneg (mul_nonneg (sub_nonneg.mpr xu)
      (sub_nonneg.mpr (pow_le_one₀ (n:=j) hx xu))) hx]

theorem cost_constant (hk : 1 ≤ k) :
    coeff k ≤ 1 / (1+Real.log k) := by
  have pos : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have nn := Real.log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast hk)
  refine csSup_le ⟨_,1/2,⟨by norm_num,by norm_num⟩,rfl⟩ ?_
  rintro _ ⟨z,⟨zp,zu⟩,rfl⟩
  rw [div_le_div_iff₀ (neg_pos.mpr (Real.log_neg zp zu)) (by positivity),one_mul]
  let x := 1-z
  have hx : 0 ≤ x := sub_nonneg.mpr zu.le
  have xu : x ≤ 1 := sub_le_self _ zp.le
  have lag : 1+Real.log k ≤ -Real.log z + k*z := by
    have b := Real.log_le_sub_one_of_pos (mul_pos pos zp)
    rw [Real.log_mul pos.ne' zp.ne'] at b
    linarith only [b]
  have save := bernoulli_save x hx xu k
  rw [show 1-x = z by unfold x; ring] at save
  have slope : x ≤ -Real.log z := by unfold x; linarith only [Real.log_le_sub_one_of_pos zp]
  have d := save.trans (mul_le_mul_of_nonneg_left slope (sub_nonneg.mpr (pow_le_one₀ hx xu)))
  change x^k * _ ≤ _
  linarith only [mul_le_mul_of_nonneg_left lag (pow_nonneg hx k),d]

open Binary

theorem fractional_log (hk : 2 ≤ k) (kn : k ≤ n) :
    Upper n k (1 + Real.log n / Real.log k) := by
  intro Q A I _ _ _ δ W p num cov
  have m : 1 ≤ k-1 := by omega
  have kn' : k - 1 + 1 ≤ Fintype.card Q := by omega
  rw [← Nat.sub_add_cancel (by omega : 1 ≤ k)] at cov
  have pos : 0 < Fintype.card Q := by omega
  let _ : Nonempty Q := Fintype.card_pos_iff.mp pos
  obtain ⟨v,hv,price⟩ := cov.reach m kn'
  refine ⟨v,hv,price.trans (mul_le_mul_of_nonneg_right ?_ (bill_nn cov.1 W))⟩
  rw [num,tailPrice,ite_eq_right (by omega : n-1 ≠ 0)]
  have kp : (0:ℝ) < (k-1:ℕ) := by exact_mod_cast m
  have lp : 0 < Real.log k := Real.log_pos (by exact_mod_cast hk)
  have x : Real.log k ≤ 1 + Real.log (k-1:ℕ) := by
    have h := Real.log_le_sub_one_of_pos (div_pos (Nat.cast_pos.mpr (by omega : 0 < k)) kp)
    rw [Real.log_div (Nat.cast_pos.mpr (by omega : 0 < k)).ne' kp.ne'] at h
    have y : (k:ℝ) / (k-1:ℕ) ≤ 2 := by
      rw [div_le_iff₀ kp]
      exact_mod_cast (by omega : k ≤ 2*(k-1))
    linarith only [y,h]
  have b := (cost_constant m).trans (one_div_le_one_div_of_le lp x)
  rw [div_eq_mul_one_div,mul_comm (Real.log n)]
  apply add_le_add_right
  exact mul_le_mul b (Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < n-1))
    (by exact_mod_cast Nat.sub_le n 1)) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n-1)))
    (by positivity)

#print axioms fractional_log

end Play
end Cerny195
