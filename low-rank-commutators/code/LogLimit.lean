/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import LogRate
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniformity for all fixed powers of the logarithm

The commutator rank may grow polylogarithmically. The resulting length
still beats a cubic divided by any fixed logarithmic power.
-/

@[expose] public section

noncomputable section

namespace Cerny188.Rates

open Filter Topology Cerny105 Cerny187.Low

def binaryLog (n : ℕ) := Real.log n / Real.log 2

theorem log_grows : Tendsto binaryLog atTop atTop :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
    (Real.log_pos (by norm_num))

theorem log_power_saving (p : ℝ) :
    Tendsto (fun n : ℕ ↦ binaryLog n ^ p * (2:ℝ)^(-exponent n)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2*p) (Real.log 2 / 51)
    (div_pos (Real.log_pos (by norm_num)) (by norm_num))).comp
      (Real.tendsto_sqrt_atTop.comp log_grows)
  apply h.congr'
  filter_upwards [log_grows.eventually (eventually_ge_atTop 0)] with n hn
  change (Real.sqrt (binaryLog n))^(2*p) *
    Real.exp (-(Real.log 2 / 51) * Real.sqrt (binaryLog n)) = _
  rw [Real.rpow_mul (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt hn,
    Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  change _ = binaryLog n ^ p * Real.exp (Real.log 2 * -(Real.sqrt (binaryLog n) / 51))
  rw [show -(Real.log 2 / 51) * Real.sqrt (binaryLog n) =
    Real.log 2 * -(Real.sqrt (binaryLog n) / 51) by ring]

theorem available_dimension (C p : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * binaryLog n ^ p ≤ (2:ℝ)^⌊exponent n⌋₊ := by
  have h := (log_power_saving p).const_mul (2*C)
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const zero_lt_one] with n hn
  have hh : (2 * (C * binaryLog n ^ p)) * (2:ℝ)^(-exponent n) ≤ 1 := by
    convert hn.le using 1
    ring
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), mul_inv_le_iff₀ (by positivity), one_mul] at hh
  have le := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (Nat.lt_floor_add_one (exponent n)).le
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one, Real.rpow_natCast] at le
  linarith only [hh, le]

universe uQ uA

/-- The size threshold is independent of both the alphabet and the minimum rank. -/
theorem polylogarithmic (C p q ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (Q : Type uQ) (A : Type uA) [Fintype Q] [DecidableEq Q]
      (δ : A → Q → Q) (k : ℕ), n = Fintype.card Q →
      (∀ a b : A, Module.finrank ℝ (LinearMap.range
        ((pull δ [a]).comp (pull δ [b]) - (pull δ [b]).comp (pull δ [a]))) ≤ k) →
      (↑(k+1) : ℝ) ≤ C * binaryLog n ^ p →
      ∃ u : List A, (∀ v : List A, (out δ u).card ≤ (out δ v).card) ∧
        (u.length:ℝ) * binaryLog n ^ q ≤ ε * (n:ℝ)^3 := by
  have grow : Tendsto exponent atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp log_grows).atTop_div_const (by norm_num)
  have rate := (log_power_saving q).const_mul 2
  rw [mul_zero] at rate
  filter_upwards [eventually_ge_atTop 1, grow.eventually (eventually_ge_atTop ((21:ℕ):ℝ)),
    available_dimension C p, log_grows.eventually (eventually_ge_atTop 0),
    rate.eventually_lt_const hε] with n hn hfloor enough hlog hrate
  intro Q A _ _ δ k nq br small
  have dim : k + 1 ≤ 2^⌊exponent n⌋₊ := by exact_mod_cast (small.trans enough)
  obtain ⟨u, minimum, cost⟩ := commutator_rate nq hn br (Nat.le_floor hfloor) dim
  refine ⟨u, minimum, ?_⟩
  calc
    _ ≤ (2*(n:ℝ)^3*(2:ℝ)^(-exponent n)) * binaryLog n ^ q :=
      mul_le_mul_of_nonneg_right cost (Real.rpow_nonneg hlog _)
    _ = (2 * (binaryLog n ^ q * (2:ℝ)^(-exponent n))) * (n:ℝ)^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hrate.le (by positivity)

#print axioms log_power_saving
#print axioms polylogarithmic

end Cerny188.Rates
