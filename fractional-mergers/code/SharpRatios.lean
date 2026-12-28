/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import ResetGap

/-!
# Sharp reset-word gaps for arbitrary and strongly connected binary automata
-/

@[expose] public section

noncomputable section

namespace Cerny195
namespace Limit

open Finset Cerny104 Cerny105
open scoped Classical

open Filter Topology Real Binary Play

variable {K : ℕ → ℕ} {θ : ℝ} {k n : ℕ}

/-- In all results, use b = false for arbitrary finite alphabets,
or b = true to restrict to strongly connected binary automata. -/
theorem G_log (b : Bool) (hk : 2 ≤ k) (kn : k ≤ n) :
    G b n k ≤ 1 + log n / log k :=
  (bracket b (basic_witness (hk.trans kn) _) (fractional_log hk kn) hk (hk.trans kn)).2

theorem G_fixed (b : Bool) (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ ↦ G b n k / log n) atTop (𝓝 (coeff k)) :=
  (fixed_groups hk).tends b (logs_top.eventually (eventually_gt_atTop 0))
    (Eventually.of_forall fun _ ↦ hk)

theorem G_growing (b : Bool) (big : Tendsto K atTop atTop)
    (rate : Tendsto (fun n : ℕ ↦ log (K n) / log n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ G b n (K n) / (log n / log (K n))) atTop (𝓝 1) := by
  refine (growing_groups big rate).tends b ?_ (big.eventually (eventually_ge_atTop 2))
  filter_upwards [logs_top.eventually (eventually_gt_atTop 0),
    (logs_top.comp big).eventually (eventually_gt_atTop 0)] with n h g
  exact div_pos h g

theorem G_power (b : Bool) (tp : 0 < θ) (tu : θ < 1)
    (lead : Tendsto (fun n : ℕ ↦ (K n:ℝ)/(n:ℝ)^θ) atTop (𝓝 1)) :
    Tendsto (fun n ↦ G b n (K n)) atTop (𝓝 (⌈1/θ⌉₊:ℝ)) := by
  have h : OnScale K θ := lead
  simpa only [div_one,step] using (power_groups h tp tu).tends b
    (Eventually.of_forall fun _ ↦ one_pos) ((h.big tp).eventually (eventually_ge_atTop 2))

theorem G_full (b : Bool) :
    Tendsto (fun n ↦ G b n n) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  exact (G_endpoint b hn).symm

theorem G_floor (b : Bool) (tp : 0 < θ) (tu : θ ≤ 1) :
    Tendsto (fun n ↦ G b n ⌊(n:ℝ)^θ⌋₊) atTop (𝓝 (⌈1/θ⌉₊:ℝ)) := by
  rcases tu.eq_or_lt with e|lt
  · subst θ
    simpa using G_full b
  exact G_power b tp lt (tendsto_nat_floor_div_atTop.comp (pow_top tp))

theorem G_ceil (b : Bool) (tp : 0 < θ) (tu : θ ≤ 1) :
    Tendsto (fun n ↦ G b n ⌈(n:ℝ)^θ⌉₊) atTop (𝓝 (⌈1/θ⌉₊:ℝ)) := by
  rcases tu.eq_or_lt with e|lt
  · subst θ
    simpa using G_full b
  exact G_power b tp lt (tendsto_nat_ceil_div_atTop.comp (pow_top tp))

theorem G_half (b : Bool) :
    Tendsto (fun n ↦ G b n ⌊(n:ℝ)^((1:ℝ)/2)⌋₊) atTop (𝓝 2) := by
  simpa using G_floor b (show (0:ℝ)<1/2 by norm_num) (by norm_num)

theorem G_below_half (b : Bool) :
    Tendsto (fun n ↦ G b n ⌊(n:ℝ)^((49:ℝ)/100)⌋₊) atTop (𝓝 3) := by
  have e : ⌈1 / ((49:ℝ) / 100)⌉₊ = 3 :=
    (Nat.ceil_le.mpr (by norm_num)).antisymm (Nat.lt_ceil.mpr (by norm_num : (2:ℕ) < 1 / ((49:ℝ) / 100)))
  simpa only [e,Nat.cast_ofNat] using G_floor b (show (0:ℝ)<49/100 by norm_num) (by norm_num)

#print axioms G_log
#print axioms G_fixed
#print axioms G_growing
#print axioms G_power
#print axioms G_floor
#print axioms G_ceil

end Limit
end Cerny195
