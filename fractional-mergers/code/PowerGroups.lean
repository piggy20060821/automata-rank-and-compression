/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import PowerBudget

/-!
# The complete staircase for powers, floors and ceilings
-/

@[expose] public section

noncomputable section

namespace Cerny195
namespace Limit

open Finset Cerny104 Cerny105
open scoped Classical

open Filter Topology Real Binary Play

variable {K : ℕ → ℕ} {θ u : ℝ}

theorem power_upper (h : OnScale K θ) (tp : 0 < θ) (tu : θ < 1) (uc : (step θ:ℝ) < u) :
    ∀ᶠ n in atTop, Upper n (K n) u := by
  obtain ⟨two,_,bound⟩ := ceiling_marks tp tu
  have ep := half_pos (sub_pos.mpr uc)
  filter_upwards [upper_step h tp tu two bound ep] with n up
  exact up.weaken (by linarith only)

theorem power_groups (h : OnScale K θ) (tp : 0 < θ) (tu : θ < 1) :
    Sharp K (step θ) (fun _ ↦ 1) := by
  have two := (ceiling_marks tp tu).1
  refine ⟨Nat.cast_pos.mpr (by omega),?_⟩
  intro l u lp lc cu
  simp only [mul_one]
  exact (power_lower (h.big tp) (h.index tp) tp tu lp lc).and (power_upper h tp tu cu)

theorem floor_groups (tp : 0 < θ) (tu : θ < 1) :
    Sharp (fun n ↦ ⌊(n:ℝ)^θ⌋₊) (step θ) (fun _ ↦ 1) :=
  power_groups (tendsto_nat_floor_div_atTop.comp (pow_top tp)) tp tu

theorem ceil_groups (tp : 0 < θ) (tu : θ < 1) :
    Sharp (fun n ↦ ⌈(n:ℝ)^θ⌉₊) (step θ) (fun _ ↦ 1) :=
  power_groups (tendsto_nat_ceil_div_atTop.comp (pow_top tp)) tp tu

#print axioms power_groups
#print axioms floor_groups
#print axioms ceil_groups

end Limit
end Cerny195
