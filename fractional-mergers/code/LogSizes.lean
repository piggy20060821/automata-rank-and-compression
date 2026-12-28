/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import FixedGroups

/-!
# Controlling the omission probability as the group size grows
-/

@[expose] public section

noncomputable section

namespace Cerny195
namespace Limit

open Finset Cerny104 Cerny105
open scoped Classical

open Filter Topology Real Binary Play

variable {K : ℕ → ℕ} {a b θ γ : ℝ}

def powerIndex (K : ℕ → ℕ) (n : ℕ) : ℝ := log (K n) / log n

def surprise (γ : ℝ) (K : ℕ → ℕ) (n : ℕ) := -log (holeRate γ (K n))

theorem sizes_for (big : Tendsto K atTop atTop) (rate : Tendsto (powerIndex K) atTop (𝓝 θ))
    (ta : θ < a) : ∀ᶠ n in atTop, 2 ≤ K n ∧ (K n:ℝ) ≤ (n:ℝ)^a := by
  filter_upwards [big.eventually (eventually_ge_atTop 2),eventually_ge_atTop (2:ℕ),
    rate.eventually_lt_const ta] with n h hn le
  have np : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have kp : (0:ℝ) < K n := by exact_mod_cast (by omega : 0 < K n)
  have lp := log_pos (show (1:ℝ) < n by exact_mod_cast hn)
  rw [powerIndex,div_lt_iff₀ lp] at le
  rw [← log_le_log_iff kp (by positivity),log_rpow np]
  exact ⟨h,le.le⟩

theorem max_size (big : Tendsto K atTop atTop) (rate : Tendsto (powerIndex K) atTop (𝓝 θ))
    (tu : θ < 1) : ∀ᶠ n in atTop, 2 ≤ K n ∧ K n ≤ n := by
  filter_upwards [sizes_for big rate tu] with n h
  rw [rpow_one] at h
  exact ⟨h.1,by exact_mod_cast h.2⟩

theorem surprise_min (big : Tendsto K atTop atTop) (gp : 0 < γ) (gu : γ < 1) :
    ∀ᶠ n in atTop, -log γ ≤ surprise γ K n := by
  filter_upwards [big.eventually (eventually_ge_atTop 2)] with n h
  obtain ⟨qp,qg,_⟩ := holeRate_ok gp gu h
  exact neg_le_neg (log_le_log qp qg)

theorem surprise_sub (big : Tendsto K atTop atTop) (gp : 0 < γ) :
    ∀ᶠ n in atTop, surprise γ K n = log (K n) - log γ := by
  filter_upwards [big.eventually (eventually_gt_atTop 0)] with n h
  rw [surprise,holeRate,log_div gp.ne' (Nat.cast_pos.mpr h).ne',neg_sub]

theorem surprise_rel (big : Tendsto K atTop atTop) (gp : 0 < γ) :
    Tendsto (fun n ↦ log (K n) / surprise γ K n) atTop (𝓝 1) := by
  have log_top := logs_top.comp big
  have far : Tendsto (surprise γ K) atTop atTop := by
    refine tendsto_atTop.2 fun r ↦ ?_
    filter_upwards [surprise_sub big gp, log_top.eventually
      (eventually_ge_atTop (r+log γ))] with n h e
    rw [h]
    exact le_sub_iff_add_le.mpr e
  have h := (tendsto_const_nhds (x:=(1:ℝ))).add
    ((tendsto_const_nhds (x:=log γ)).div_atTop far)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [surprise_sub big gp,far.eventually (eventually_gt_atTop 0)] with n eq pos
  change 1 + log γ / surprise γ K n = _
  field_simp
  linarith only [eq]

end Limit
end Cerny195
