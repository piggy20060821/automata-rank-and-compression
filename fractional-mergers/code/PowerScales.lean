/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import IndexBound

/-!
# Power scales, one-state shifts and the borderline coefficient
-/

@[expose] public section

noncomputable section

namespace Cerny195
namespace Limit

open Finset Cerny104 Cerny105
open scoped Classical

open Filter Topology Real Binary Play

variable {K : ℕ → ℕ} {θ e : ℝ} {m : ℕ}

def OnScale (K : ℕ → ℕ) (θ : ℝ) :=
  Tendsto (fun n : ℕ ↦ (K n:ℝ)/(n:ℝ)^θ) atTop (𝓝 1)

theorem OnScale.big (h : OnScale K θ) (tp : 0 < θ) : Tendsto K atTop atTop := by
  rw [← tendsto_natCast_atTop_iff (R:=ℝ)]
  have far := Tendsto.pos_mul_atTop one_pos h (pow_top tp)
  refine far.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact div_mul_cancel₀ _ (by positivity : (n:ℝ)^θ ≠ 0)

theorem OnScale.index (h : OnScale K θ) (tp : 0 < θ) :
    Tendsto (powerIndex K) atTop (𝓝 θ) := by
  have lim := ((Tendsto.log h one_ne_zero).div_atTop logs_top).add_const θ
  rw [zero_add] at lim
  refine lim.congr' ?_
  filter_upwards [(h.big tp).eventually (eventually_gt_atTop 0),
    eventually_ge_atTop (2:ℕ)] with n kp hn
  have np : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have lp : 0 < log n := log_pos (by exact_mod_cast hn)
  change log ((K n:ℝ)/(n:ℝ)^θ)/log n + θ = _
  rw [powerIndex,log_div (Nat.cast_pos.mpr kp).ne' (by positivity),log_rpow np]
  field_simp
  ring

def prior (K : ℕ → ℕ) (n : ℕ) := K n-1

theorem OnScale.prior (h : OnScale K θ) (tp : 0 < θ) : OnScale (Limit.prior K) θ := by
  have a := Tendsto.sub h ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop (pow_top tp))
  rw [sub_zero] at a
  refine a.congr' ?_
  filter_upwards [(h.big tp).eventually (eventually_ge_atTop 1)] with n hk
  change (K n:ℝ)/(n:ℝ)^θ - 1/(n:ℝ)^θ = ((K n-1:ℕ):ℝ)/(n:ℝ)^θ
  rw [Nat.cast_sub hk,Nat.cast_one,sub_div]

theorem OnScale.power (h : OnScale K θ) (m : ℕ) :
    Tendsto (fun n ↦ (K n:ℝ)^m / (n:ℝ)^(θ*m)) atTop (𝓝 1) := by
  have a := Tendsto.pow h m
  rw [one_pow] at a
  refine a.congr fun n ↦ ?_
  rw [div_pow,rpow_mul_natCast (Nat.cast_nonneg _)]

theorem OnScale.margin (h : OnScale K θ) (ep : 0 < e) (bound : 1 ≤ θ*m) :
    ∀ᶠ n in atTop, (1-e)*((n-1:ℕ):ℝ) ≤ (K n:ℝ)^m := by
  filter_upwards [eventually_ge_atTop (1:ℕ),
    (h.power m).eventually_const_lt (sub_lt_self 1 ep)] with n hn le
  have pos : (0:ℝ) < n := Nat.cast_pos.mpr hn
  by_cases es : 1-e ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg es (Nat.cast_nonneg _)).trans (by positivity)
  have small : ((n-1:ℕ):ℝ) ≤ (n:ℝ)^(θ*m) := calc
    _ ≤ (n:ℝ) := by exact_mod_cast Nat.sub_le _ _
    _ = (n:ℝ)^(1:ℝ) := (rpow_one _).symm
    _ ≤ _ := rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) bound
  exact (mul_le_mul_of_nonneg_left small (le_of_not_ge es)).trans
    ((lt_div_iff₀ (by positivity)).mp le).le

end Limit
end Cerny195
