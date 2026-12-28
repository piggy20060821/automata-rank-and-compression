/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import TrialCount

/-!
# The optimal logarithmic constant for every fixed group size
-/

@[expose] public section

noncomputable section

namespace Cerny195
namespace Limit

open Finset Cerny104 Cerny105
open scoped Classical

open Filter Topology Real Binary Play

variable {k : ℕ} {l u : ℝ}

theorem fixed_lower (hk : 2 ≤ k) (lp : 0 < l) (lc : l < coeff k) :
    ∀ᶠ n : ℕ in atTop, Witness n k (l*log n) := by
  have non : (moduli k).Nonempty := ⟨_,1/2,⟨by norm_num,by norm_num⟩,rfl⟩
  obtain ⟨_,⟨q,⟨qp,qs⟩,rfl⟩,lt⟩ := exists_lt_of_lt_csSup non lc
  have dp := neg_pos.mpr (log_neg qp qs)
  have tgt := (lt_div_iff₀ dp).mp lt
  obtain ⟨ρ,lo,up⟩ := exists_between tgt
  have rp := (mul_pos lp dp).trans lo
  obtain ⟨b,a,bp,ba,au,save⟩ := choose_exponents (mul_pos lp dp) lo
  have ap := bp.trans ba
  let D : ℕ → ℝ := fun _ ↦ -log q
  have slow := trial_slow (D:=D) bp dp (Eventually.of_forall (fun _ ↦ le_rfl))
  have test := trial_budget (D:=D) bp (Eventually.of_forall fun _ ↦ dp)
  have gain := trial_gain (H:=fun _ ↦ 1) (D:=D) rp (Eventually.of_forall fun _ ↦ one_pos)
    (tendsto_const_nhds (x:=1/(-log q)))
    (show l < b*ρ*(1/(-log q)) by rw [← div_eq_mul_one_div]; exact (lt_div_iff₀ dp).mpr save)
  filter_upwards [full_shape ap au,small_risk ap au ba slow,test,gain,
    dense_fix ap (by omega : 1 ≤ k) (sub_pos.mpr up),
    (pow_top ap).eventually (eventually_ge_atTop (k:ℝ))] with n fit risk h le dense cap
  rw [div_one] at le
  exact (fixed_suff (fit.2 k hk cap) qp qs rp up (risk q qp h) dense).weaken le

theorem fixed_upper (hk : 2 ≤ k) (cu : coeff k < u) :
    ∀ᶠ n : ℕ in atTop, Upper n k (u*log n) := by
  have pos := sub_pos.mpr cu
  filter_upwards [eventually_ge_atTop k,
    logs_top.eventually (eventually_ge_atTop (2*(k:ℝ)/(u-coeff k)))] with n kn h
  intro Q A I _ _ _ δ w p num cov
  obtain ⟨v,hv,e⟩ := cov.reset hk (num.symm ▸ kn)
  refine ⟨v,hv,e.trans (mul_le_mul_of_nonneg_right ?_ (bill_nn cov.1 w))⟩
  rw [num]
  have step := (div_le_iff₀ pos).mp h
  linarith only [step,show 0 ≤ 2*(k:ℝ)*(1/(n:ℝ)) by positivity]

theorem fixed_groups (hk : 2 ≤ k) :
    Sharp (fun _ ↦ k) (coeff k) (fun n ↦ log n) := by
  refine ⟨coeff_pos (by omega),?_⟩
  intro l u lp lc cu
  exact (fixed_lower hk lp lc).and (fixed_upper hk cu)

#print axioms fixed_groups

end Limit
end Cerny195
