/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import ExactExample

/-!
# A certified numerical interval for the constant for pairs
-/

@[expose] public section

noncomputable section

namespace Cerny195
namespace Limit

open Finset Cerny104 Cerny105
open scoped Classical

open Filter Topology Real Binary Play

def anchor : ℝ := 2846685/10000000
def capPair : ℝ := 2*anchor*(1-anchor)

theorem anchor_pos : 0 < anchor := by norm_num [anchor]

theorem lower_log_two : (69:ℝ)/100 < log 2 := by
  rw [← Real.exp_lt_exp,Real.exp_log (by norm_num : (0:ℝ)<2)]
  refine (Real.exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 7)).trans_lt ?_
  norm_num [sum_range_succ,Nat.factorial]

theorem anchor_interval :
    (12564295:ℝ)/10000000 < -log anchor ∧ -log anchor < (12564305:ℝ)/10000000 := by
  have a : Real.exp (62821475/100000000) < 18742617/10000000 := by
    refine (Real.exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 9)).trans_lt ?_
    norm_num [sum_range_succ,Nat.factorial]
  have b : 18742623/10000000 < Real.exp (62821525/100000000) := by
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 9)
    norm_num [sum_range_succ,Nat.factorial]
  have eq (x : ℝ) : Real.exp ((x+x)+log anchor) = (Real.exp x)^2 * anchor := by
    rw [exp_add,exp_add,exp_log anchor_pos,sq]
  constructor
  · have bound : Real.exp (62821475/100000000+62821475/100000000+log anchor) <
        Real.exp 0 := by
      rw [eq,exp_zero]
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le a.le 2)
        anchor_pos.le).trans_lt ?_
      norm_num [anchor]
    linarith only [exp_lt_exp.mp bound]
  have bound : Real.exp 0 < Real.exp (62821525/100000000+62821525/100000000+log anchor) := by
    rw [eq,exp_zero]
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) b.le 2) anchor_pos.le)
    norm_num [anchor]
  linarith only [exp_lt_exp.mp bound]

theorem tangent_low {z : ℝ} (zp : 0 < z) (zu : z ≤ 2/5) :
    (1-z)^2 ≤ capPair * (-log z) := by
  let t := √(z/anchor)
  have tp : 0 < t := sqrt_pos.mpr (div_pos zp anchor_pos)
  have e : z = anchor*t^2 := by
    unfold t
    rw [sq_sqrt (div_pos zp anchor_pos).le,mul_div_cancel₀ _ anchor_pos.ne']
  have tu : t ≤ 6/5 := by
    by_contra! h
    have lt : (6/5:ℝ)^2 < t^2 := by gcongr
    unfold anchor at e
    linarith only [lt,e,zu]
  have pos : 0 < capPair := by norm_num [capPair,anchor]
  have edge : (1-anchor)^2 ≤ capPair*(-log anchor) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left anchor_interval.1.le pos.le)
    norm_num [capPair,anchor]
  have sq_bound : anchor^2 * (t+1)^2 ≤ capPair := by
    have le : (t+1)^2 ≤ (6/5+1:ℝ)^2 := by gcongr
    refine (mul_le_mul_of_nonneg_left le (sq_nonneg _)).trans ?_
    norm_num [capPair,anchor]
  have tangent : -log anchor - 2*(t-1) ≤ -log z := by
    rw [e,log_mul anchor_pos.ne' (by positivity),log_pow]
    push_cast
    linarith only [log_le_sub_one_of_pos tp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left tangent pos.le)
  rw [e]
  have gain := mul_nonneg (sub_nonneg.mpr sq_bound) (sq_nonneg (t-1))
  unfold capPair at *
  linarith only [gain,edge]

theorem tangent_right {z : ℝ} (zp : 2/5 ≤ z) (zu : z < 1) :
    (1-z)^2 ≤ capPair * (-log z) := by
  have cp : 0 < capPair := by norm_num [capPair,anchor]
  have pos : 0 < z := by linarith only [zp]
  rcases le_total z (3/5) with h|h
  · have tan : 69/100 + 1 - 2*z ≤ -log z := by
      have e := log_le_sub_one_of_pos (show 0 < 2*z by positivity)
      rw [log_mul (by norm_num : (2:ℝ) ≠ 0) pos.ne'] at e
      linarith only [e,lower_log_two]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left tan cp.le)
    unfold capPair anchor
    linarith only [mul_nonneg (sub_nonneg.mpr zp) (sub_nonneg.mpr h),zp]
  have easy : 1-z ≤ capPair := by unfold capPair anchor; linarith only [h]
  rw [sq]
  exact mul_le_mul easy (by linarith only [log_le_sub_one_of_pos pos]) (sub_pos.mpr zu).le cp.le

theorem pair_interval : (407264:ℝ)/1000000 < coeff 2 ∧ coeff 2 < (407265:ℝ)/1000000 := by
  have up : anchor < 1 := by norm_num [anchor]
  have den := neg_pos.mpr (log_neg anchor_pos up)
  have test : (1-anchor)^2/(-log anchor) ∈ moduli 2 := ⟨_,⟨anchor_pos,up⟩,rfl⟩
  constructor
  · refine lt_of_lt_of_le ?_ (le_csSup (s:=moduli 2) ⟨1,coeff_le_one (by decide)⟩ test)
    rw [lt_div_iff₀ den]
    refine (mul_le_mul_of_nonneg_left anchor_interval.2.le (by norm_num)).trans_lt ?_
    norm_num [anchor]
  refine lt_of_le_of_lt (b:=capPair) ?_ (by norm_num [capPair,anchor])
  refine csSup_le ⟨_,test⟩ ?_
  rintro _ ⟨z,⟨zp,zu⟩,rfl⟩
  rw [div_le_iff₀ (neg_pos.mpr (log_neg zp zu))]
  rcases le_total z (2/5) with h|h
  · exact tangent_low zp h
  exact tangent_right h zu

#print axioms pair_interval

end Limit

end Cerny195
