/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import PowerScales

/-!
# Bounding all nonterminal steps, including at integer transitions
-/

@[expose] public section

noncomputable section

namespace Cerny195
namespace Limit

open Finset Cerny104 Cerny105
open scoped Classical

open Filter Topology Real Binary Play

variable {K : ℕ → ℕ} {θ e : ℝ} {m : ℕ}

def cut (n : ℕ) := 2*log n

theorem cut_slow : Slow cut := (Slow.literal 2).mul Slow.logs

theorem OnScale.cut_le (h : OnScale K θ) (tp : 0 < θ) :
    ∀ᶠ n in atTop, cut n ≤ K n := by
  have small := (cut_slow _ tp).eventually_lt_const (show (0:ℝ)<1/2 by norm_num)
  filter_upwards [eventually_gt_atTop (0:ℕ),small,
    Tendsto.eventually_const_lt (show (1:ℝ)/2 < 1 by norm_num) h] with n hn lo hi
  exact ((div_lt_div_iff_of_pos_right (by positivity : 0 < (n:ℝ)^θ)).mp (lo.trans hi)).le

theorem OnScale.short (h : OnScale K θ) (large : 1 < θ*m) :
    ∀ᶠ n in atTop, ((n-1:ℕ):ℝ)*(cut n)^m < (K n:ℝ)^m := by
  have small := (cut_slow.pow m) _ (sub_pos.mpr large)
  filter_upwards [eventually_gt_atTop (0:ℕ),
    small.eventually_lt_const (show (0:ℝ)<1/2 by norm_num),
    (h.power m).eventually_const_lt (show (1:ℝ)/2<1 by norm_num)] with n hn lo hi
  have np := (Nat.cast_pos.mpr hn : (0:ℝ) < n)
  have cap := lo.trans hi
  rw [rpow_sub np,rpow_one,div_div_eq_mul_div,
    div_lt_div_iff_of_pos_right (by positivity : 0 < (n:ℝ)^(θ*(m:ℝ))),mul_comm] at cap
  have nn := pow_nonneg (show 0 ≤ cut n from mul_nonneg (by norm_num)
    (log_natCast_nonneg _)) m
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le n 1)) nn).trans_lt cap

theorem fee_small (ep : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ((n-1:ℕ):ℝ)*ticket (cut n) ≤ e := by
  have h := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_gt_atTop (0:ℕ),h.eventually_lt_const ep] with n hn bound
  have np := (Nat.cast_pos.mpr hn : (0:ℝ) < n)
  calc
    _ ≤ (n:ℝ)*ticket (cut n) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le n 1)) (exp_pos _).le
    _ = 1/(n:ℝ) := by
      rw [ticket,cut,exp_neg,two_mul,exp_add,exp_log np]
      field_simp
    _ ≤ _ := bound.le

theorem upper_step (h : OnScale K θ) (tp : 0 < θ) (tu : θ < 1) (mp : 2 ≤ m)
    (bound : 1 ≤ θ*m) (ep : 0 < e) :
    ∀ᶠ n in atTop, Upper n (K n) ((m:ℝ)+e+e) := by
  have priorScale := h.prior tp
  have big : 1 < θ*((m+1:ℕ):ℝ) := by push_cast; linarith only [tp,bound]
  filter_upwards [max_size (h.big tp) (h.index tp) tu,
    priorScale.short big,priorScale.margin ep bound,priorScale.cut_le tp,
    logs_top.eventually (eventually_gt_atTop 0),fee_small ep] with n sz stop trans cap pos fee
  intro Q A I _ _ _ δ w p num cov
  have h1 : 1 ≤ prior K n := by unfold prior; omega
  have eq : prior K n + 1 = K n := Nat.sub_add_cancel (by omega)
  have rp : 0 < cut n := mul_pos (by norm_num) pos
  rw [← eq] at cov
  obtain ⟨v,hv,cost⟩ := cov.staircase h1 (by omega) (s:=n-1) (by rw [num]) rp cap mp
    ep.le stop trans
  exact ⟨v,hv,cost.trans (mul_le_mul_of_nonneg_right (by gcongr) (bill_nn cov.1 w))⟩

end Limit
end Cerny195
