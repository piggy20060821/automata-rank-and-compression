/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import AllOrders

/-!
# Simultaneous avoidance of every word shorter than the prescribed budget
-/

@[expose] public section

noncomputable section

namespace Cerny195
namespace Limit

open Finset Cerny104 Cerny105
open scoped Classical

open Filter Topology Real Binary Play

variable {a b q : ℝ} {M L j : ℕ}

theorem risk_lt (mp : 0 < M) (gap :
    (((j:ℝ)+1)*L*log 2 + log (M:ℝ)+log 2) * ((j:ℝ)^2+1) < ((M:ℝ)-1)*q^j) :
    risk M L j q < 1/2 := by
  have r : (0:ℝ) < M := by exact_mod_cast mp
  unfold risk tailMiss
  rw [← log_lt_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) r.ne',log_pow,log_exp,log_div one_ne_zero (by norm_num),log_one]
  push_cast
  have e := (lt_div_iff₀ (show 0 < (j:ℝ)^2+1 by positivity)).mpr gap
  rw [neg_mul,neg_div,mul_comm (q^j)]
  linarith only [e]

theorem small_risk {J : ℕ → ℕ} (ha : 0 < a) (au : a < 1) (gap : b < a)
    (small : Slow (fun n ↦ (J n:ℝ))) :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℝ, 0 < y → (J n:ℝ)*(-log y) ≤ b*log n →
      risk (modulus a n) (delay n) (J n) y < 1/2 := by
  have negligible := ((((small.add (Slow.literal 1)).mul delay_slow).mul
    (Slow.literal (log 2))).add Slow.logs).add (Slow.literal (log 2))
  have rate := negligible.mul ((small.pow 2).add (Slow.literal 1))
  filter_upwards [eventually_ge_atTop (1:ℕ),full_shape ha au,
    rate.below (sub_pos.mpr gap)] with n hn sz u
  intro y yp logbound
  have np : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have many := (modulus_bounds ha hn).1
  have mp : 0 < modulus a n := by unfold modulus; omega
  have logle := log_le_log (show (0:ℝ) < modulus a n by exact_mod_cast mp)
    (show (modulus a n:ℝ) ≤ n by exact_mod_cast sz.1)
  have decay : (n:ℝ)^(-b) ≤ y^(J n) := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_rpow np,log_pow]
    linarith only [logbound]
  refine risk_lt mp ?_
  calc
    _ ≤ (((J n:ℝ)+1)*delay n*log 2 + log n + log 2)*((J n:ℝ)^2+1) := by
      gcongr
    _ < (n:ℝ)^(a-b) := u
    _ = (n:ℝ)^a * (n:ℝ)^(-b) := by rw [sub_eq_add_neg,Real.rpow_add np]
    _ ≤ _ := mul_le_mul (by linarith only [many]) decay (by positivity)
      (by linarith only [many,show 0 < (n:ℝ)^a by positivity])

theorem dense_fix {k : ℕ} {ε : ℝ} (ha : 0 < a) (hk : 1 ≤ k) (ep : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (modulus a n:ℝ)^k *
      Real.exp (-(ε^2/(4*(k:ℝ)^2))*modulus a n) < 1/2 := by
  let c := ε^2/(4*(k:ℝ)^2)
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  have cp : 0 < c := by unfold c; positivity
  have li : Tendsto (fun x : ℝ ↦ log x / x) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have small : Tendsto (fun x : ℝ ↦ (k:ℝ)*(log x/x)+log 2/x) atTop (𝓝 0) := by
    simpa using (li.const_mul (k:ℝ)).add
      ((tendsto_const_nhds (x:=log 2)).div_atTop tendsto_id)
  filter_upwards [(modulus_top ha).eventually (small.eventually_lt_const cp),
    (modulus_top ha).eventually (eventually_gt_atTop 0)] with n h m
  let u := (modulus a n:ℝ)
  change (k:ℝ)*(log u/u)+log 2/u < c at h
  rw [← mul_div_assoc,← add_div,div_lt_iff₀ m] at h
  change u^k * Real.exp (-c*u) < 1 / 2
  have pos : 0 < u := m
  rw [← log_lt_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_exp,log_div one_ne_zero (by norm_num),log_one]
  linarith only [h]

end Limit
end Cerny195
