/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import CoefficientEstimate
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Subpower sequences and the cost of the binary counter
-/

@[expose] public section

noncomputable section

namespace Cerny195
namespace Limit

open Finset Cerny104 Cerny105
open scoped Classical

open Filter Topology Real Binary Play

def Slow (f : ℕ → ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → Tendsto (fun n : ℕ ↦ f n / (n:ℝ)^a) atTop (𝓝 0)

variable {a b : ℝ} {f g : ℕ → ℝ}

theorem pow_top (a0 : 0 < a) :
    Tendsto (fun n : ℕ ↦ (n:ℝ)^a) atTop atTop :=
  (tendsto_rpow_atTop a0).comp tendsto_natCast_atTop_atTop

theorem logs_top : Tendsto (fun n : ℕ ↦ log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem Slow.literal (c : ℝ) : Slow (fun _ ↦ c) :=
  fun _ a0 ↦ tendsto_const_nhds.div_atTop (pow_top a0)

theorem Slow.logs : Slow (fun n ↦ log n) :=
  fun _ a0 ↦ (isLittleO_log_rpow_atTop a0).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

theorem Slow.add (hf : Slow f) (hg : Slow g) : Slow (fun n ↦ f n+g n) := by
  intro r u
  simpa only [add_div,add_zero] using (hf r u).add (hg r u)

theorem Slow.mul (hf : Slow f) (hg : Slow g) : Slow (fun n ↦ f n*g n) := by
  intro r u
  have h := (hf (r/2) (half_pos u)).mul (hg (r/2) (half_pos u))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  change f n / (n:ℝ)^(r/2) * (g n / (n:ℝ)^(r/2)) = _
  rw [div_mul_div_comm,← Real.rpow_add (Nat.cast_pos.mpr hn),add_halves]

theorem Slow.pow (hf : Slow f) (k : ℕ) : Slow (fun n ↦ (f n)^k) := by
  induction k with
  | zero => simpa only [pow_zero] using Slow.literal 1
  | succ k ih => simpa only [pow_succ] using ih.mul hf

theorem Slow.smaller (hf : Slow f) (le : ∀ᶠ n in atTop, 0 ≤ g n ∧ g n ≤ f n) : Slow g := by
  intro r u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hf r u)
  · filter_upwards [le] with n h
    exact div_nonneg h.1 (by positivity)
  filter_upwards [le] with n h
  exact div_le_div_of_nonneg_right h.2 (by positivity)

theorem Slow.below (hf : Slow f) (a0 : 0 < a) :
    ∀ᶠ n in atTop, f n < (n:ℝ)^a := by
  filter_upwards [eventually_gt_atTop (0:ℕ),(hf a a0).eventually_lt_const one_pos] with n hn h
  exact (div_lt_one (by positivity : 0 < (n:ℝ)^a)).mp h

def width (n : ℕ) := ⌈log n / log 2⌉₊
def delay (n : ℕ) := (width n+3)^2
def part (n : ℕ) := (delay n:ℝ)/(delay n+width n+3:ℝ)

theorem log_two : 0 < log 2 := log_pos (by norm_num)

theorem width_large : Tendsto (fun n ↦ (width n:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp
    (tendsto_nat_ceil_atTop.comp (logs_top.atTop_div_const log_two))

theorem width_bits {n : ℕ} (hn : 0 < n) : n ≤ 2^width n := by
  have h := (div_le_iff₀ log_two).mp (Nat.le_ceil (log n/log 2))
  rw [← log_pow] at h
  have e := (log_le_log_iff (Nat.cast_pos.mpr hn) (by positivity)).mp h
  exact_mod_cast e

theorem width_slow : Slow (fun n ↦ (width n:ℝ)) := by
  apply ((Slow.logs.mul (Slow.literal (log 2)⁻¹)).add (Slow.literal 1)).smaller
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  rw [← div_eq_mul_inv]
  exact ⟨Nat.cast_nonneg _, (Nat.ceil_lt_add_one (div_nonneg (log_nonneg
    (show (1:ℝ) ≤ n by exact_mod_cast hn)) log_two.le)).le⟩

theorem delay_slow : Slow (fun n ↦ (delay n:ℝ)) := by
  simpa only [delay,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat] using
    (width_slow.add (Slow.literal 3)).pow 2

theorem part_limit : Tendsto part atTop (𝓝 1) := by
  have top : Tendsto (fun n ↦ (width n:ℝ)+4) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_right (by norm_num)) width_large
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop top)
  rw [sub_zero] at h
  refine h.congr (fun n ↦ ?_)
  unfold part delay
  push_cast
  change 1-1/((width n:ℝ)+4) = _
  have pos : 0 < ((width n:ℝ)+3)^2+width n+3 := by positivity
  field_simp
  ring

end Limit
end Cerny195
