/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import Sufficient

/-!
# Choosing an integer number of tests without an asymptotic rounding loss
-/

@[expose] public section

noncomputable section

namespace Cerny195
namespace Limit

open Finset Cerny104 Cerny105
open scoped Classical

open Filter Topology Real Binary Play

variable {a b c l u ρ : ℝ} {D H : ℕ → ℝ}

def trials (b : ℝ) (D : ℕ → ℝ) (n : ℕ) : ℕ := ⌊b * log n / D n⌋₊

theorem trial_budget (bp : 0 < b) (dp : ∀ᶠ n in atTop, 0 < D n) :
    ∀ᶠ n in atTop, (trials b D n:ℝ) * D n ≤ b * log n := by
  filter_upwards [dp,logs_top.eventually (eventually_gt_atTop 0)] with n h g
  exact (le_div_iff₀ h).mp (Nat.floor_le (by positivity))

theorem trial_slow (bp : 0 < b) (cp : 0 < c) (low : ∀ᶠ n in atTop, c ≤ D n) :
    Slow (fun n ↦ (trials b D n:ℝ)) := by
  apply ((Slow.literal (b/c)).mul Slow.logs).smaller
  filter_upwards [low,trial_budget bp (low.mono fun _ h ↦ cp.trans_le h)] with n h g
  refine ⟨Nat.cast_nonneg _,?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ cp]
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans g

theorem trial_gain (rp : 0 < ρ) (hp : ∀ᶠ n in atTop, 0 < H n)
    (lim : Tendsto (fun n ↦ H n / D n) atTop (𝓝 c)) (enough : l < b*ρ*c) :
    ∀ᶠ n : ℕ in atTop, l*(log n/H n) ≤ ratio (delay n) (width n) (trials b D n) ρ := by
  have h := ((lim.const_mul (b*ρ)).mul part_limit)
  rw [mul_one] at h
  filter_upwards [hp,logs_top.eventually (eventually_gt_atTop 0),
    h.eventually_const_lt enough] with n hn gn limn
  have nn : 0 ≤ part n := by unfold part; positivity
  have le : 0 ≤ log n / H n := div_nonneg gn.le hn.le
  change l*_ ≤ ((trials b D n:ℝ) + 1)*ρ*part n
  calc
    _ ≤ (b*ρ*(H n/D n)*part n)*(log n/H n) := mul_le_mul_of_nonneg_right limn.le le
    _ = (b*log n/D n)*ρ*part n := by
      rw [div_eq_mul_inv (H n),div_eq_mul_inv (b*log n)]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le rp.le) nn

theorem choose_exponents (lp : 0 < l) (less : l < ρ) :
    ∃ b a : ℝ, 0 < b ∧ b < a ∧ a < 1 ∧ l < b * ρ := by
  have rp := lp.trans less
  obtain ⟨b,lo,hi⟩ := exists_between ((div_lt_one rp).mpr less)
  obtain ⟨a,small,big⟩ := exists_between hi
  exact ⟨b,a,(div_pos lp rp).trans lo,small,big,(div_lt_iff₀ rp).mp lo⟩

/-- Uniform upper bounds and strongly connected binary witnesses, with matching scale. -/
def Sharp (K : ℕ → ℕ) (c : ℝ) (S : ℕ → ℝ) : Prop :=
  0 < c ∧ ∀ l u : ℝ, 0 < l → l < c → c < u →
  ∀ᶠ n in atTop, Witness n (K n) (l*S n) ∧ Upper n (K n) (u*S n)

end Limit
end Cerny195
