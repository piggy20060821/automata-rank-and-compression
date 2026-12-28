/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import GrowingGroups

/-!
# A binary lower bound throughout each interval of polynomial growth
-/

@[expose] public section

noncomputable section

namespace Cerny195
namespace Limit

open Finset Cerny104 Cerny105
open scoped Classical

open Filter Topology Real Binary Play

variable {K : ℕ → ℕ} {j m : ℕ} {θ γ l : ℝ}

theorem sparse_fixed (big : Tendsto K atTop atTop)
    (rate : Tendsto (powerIndex K) atTop (𝓝 θ)) (gp : 0 < γ) :
    Tendsto (fun n : ℕ ↦ (j:ℝ)*surprise γ K n / log n) atTop (𝓝 (j*θ)) := by
  have h := (rate.sub ((tendsto_const_nhds (x:=log γ)).div_atTop logs_top)).const_mul (j:ℝ)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [surprise_sub big gp] with n hn
  change j*(powerIndex K n - log γ / log n) = _
  rw [hn,powerIndex,← sub_div,← mul_div_assoc]

theorem lower_step (big : Tendsto K atTop atTop)
    (rate : Tendsto (powerIndex K) atTop (𝓝 θ))
    (tp : 0 < θ) (one : 1 ≤ j) (ju : (j:ℝ)*θ < 1)
    (lp : 0 < l) (lm : l < (j:ℝ)+1) :
    ∀ᶠ n in atTop, Witness n (K n) l := by
  have mp : (0:ℝ) < j+1 := by positivity
  obtain ⟨γ,gp,gs,dens⟩ := set_density (div_pos lp mp) ((div_lt_one mp).mpr lm)
  obtain ⟨b,jb,bu⟩ := exists_between ju
  obtain ⟨a,ba,au⟩ := exists_between bu
  have ta := (le_mul_of_one_le_left tp.le (show (1:ℝ) ≤ j by exact_mod_cast one)).trans_lt
    (jb.trans ba)
  have test : ∀ᶠ n : ℕ in atTop, (j:ℝ)*(-log (holeRate γ (K n))) ≤ b*log n := by
    filter_upwards [(sparse_fixed big rate gp).eventually_lt_const jb,
      logs_top.eventually (eventually_gt_atTop 0)] with n h hn
    exact (div_le_iff₀ hn).mp h.le
  have witness := moving_sequence (J:=fun _ ↦ j) (tp.trans ta) au ba gp gs
    (Slow.literal _) (sizes_for big rate ta) test
  have gain := part_limit.const_mul (((j:ℝ)+1)*(1-2*γ))
  rw [mul_one] at gain
  rw [div_lt_iff₀ mp,mul_comm] at dens
  filter_upwards [witness,gain.eventually_const_lt dens] with n h e
  exact h.weaken e.le

def step (θ : ℝ) : ℕ := ⌈1/θ⌉₊

theorem ceiling_marks (tp : 0 < θ) (tu : θ < 1) :
    2 ≤ step θ ∧ ((step θ:ℝ)-1)*θ < 1 ∧ 1 ≤ θ*step θ := by
  have lo := (div_le_iff₀ tp).mp (Nat.le_ceil (1/θ))
  have hi := Nat.ceil_lt_add_one (show 0 ≤ 1/θ by positivity)
  have two : 1 < step θ := Nat.lt_ceil.mpr (by
    rw [Nat.cast_one]
    exact (one_lt_div tp).mpr tu)
  refine ⟨two,?_,?_⟩
  · rw [← lt_div_iff₀ tp]
    exact sub_lt_iff_lt_add.mpr hi
  rw [mul_comm]
  exact lo

theorem power_lower (big : Tendsto K atTop atTop)
    (rate : Tendsto (powerIndex K) atTop (𝓝 θ))
    (tp : 0 < θ) (tu : θ < 1) (lp : 0 < l) (lm : l < step θ) :
    ∀ᶠ n in atTop, Witness n (K n) l := by
  obtain ⟨two,ju,_⟩ := ceiling_marks tp tu
  have jp : 1 ≤ step θ - 1 := by omega
  rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub (by omega : 1 ≤ step θ),Nat.cast_one] at ju
  apply lower_step big rate tp jp ju lp
  rw [Nat.cast_sub (by omega : 1 ≤ step θ),Nat.cast_one,sub_add_cancel]
  exact lm

end Limit
end Cerny195
