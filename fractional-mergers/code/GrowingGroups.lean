/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import LogSizes

/-!
# Growing group sizes of index zero
-/

@[expose] public section

noncomputable section

namespace Cerny195
namespace Limit

open Finset Cerny104 Cerny105
open scoped Classical

open Filter Topology Real Binary Play

variable {K : ℕ → ℕ} {l u : ℝ}

theorem set_density (lp : 0 < l) (lo : l < 1) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1/2 ∧ l < 1-2*γ := by
  refine ⟨(1-l)/4,?_⟩
  constructor
  · linarith
  constructor <;> linarith

theorem growing_lower (big : Tendsto K atTop atTop) (rate : Tendsto (powerIndex K) atTop (𝓝 0))
    (lp : 0 < l) (lc : l < 1) :
    ∀ᶠ n in atTop, Witness n (K n) (l*(log n/log (K n))) := by
  obtain ⟨γ,gp,gs,dens⟩ := set_density lp lc
  obtain ⟨b,a,bp,ba,au,save⟩ := choose_exponents lp dens
  have gu : γ < 1 := by linarith only [gs]
  have ap := bp.trans ba
  have low := surprise_min big gp gu
  have cp := neg_pos.mpr (log_neg gp gu)
  have slow := trial_slow bp cp low
  have test := trial_budget bp (low.mono fun _ h ↦ cp.trans_le h)
  have gain := trial_gain (H:=fun n ↦ log (K n)) (lp.trans dens)
    ((logs_top.comp big).eventually (eventually_gt_atTop 0)) (surprise_rel big gp)
    (show l < b*(1-2*γ)*1 by rwa [mul_one])
  filter_upwards [gain,moving_sequence ap au ba gp gs slow (sizes_for big rate ap) test]
    with n e w
  exact w.weaken e

theorem growing_upper (big : Tendsto K atTop atTop) (rate : Tendsto (powerIndex K) atTop (𝓝 0))
    (cu : 1 < u) :
    ∀ᶠ n in atTop, Upper n (K n) (u*(log n/log (K n))) := by
  filter_upwards [max_size big rate one_pos,logs_top.eventually (eventually_gt_atTop 0),
    rate.eventually_lt_const (sub_pos.mpr cu)] with n h pn le
  have pos := log_pos (show (1:ℝ) < K n by exact_mod_cast h.1)
  apply (fractional_log h.1 h.2).weaken
  rw [powerIndex,div_lt_iff₀ pn] at le
  rw [← mul_div_assoc,le_div_iff₀ pos,add_mul,div_mul_cancel₀ _ pos.ne']
  linarith only [le]

theorem growing_groups (big : Tendsto K atTop atTop)
    (rate : Tendsto (powerIndex K) atTop (𝓝 0)) :
    Sharp K 1 (fun n ↦ log n/log (K n)) := by
  refine ⟨one_pos,?_⟩
  intro l u lp lc cu
  exact (growing_lower big rate lp lc).and (growing_upper big rate cu)

#print axioms growing_groups

end Limit
end Cerny195
