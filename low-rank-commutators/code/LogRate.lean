/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import UniformRate
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt

/-!
# The real-valued rate for the minimum length

The affordable integer exponent is the floor of the square root of the
base-two logarithm divided by 51. Rounding down costs a factor of at most two.
-/

@[expose] public section

noncomputable section

namespace Cerny188.Rates

open Cerny105 Cerny187.Low

def exponent (n : ℕ) : ℝ := Real.sqrt (Real.log n / Real.log 2) / 51

theorem affordable {n : ℕ} (hn : 1 ≤ n) :
    2^(2601*⌊exponent n⌋₊^2) ≤ n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hpos := div_nonneg (Real.log_nonneg hn') h2.le
  have hround := Nat.floor_le (show 0 ≤ exponent n by unfold exponent; positivity)
  change (⌊exponent n⌋₊ : ℝ) ≤ Real.sqrt (Real.log n / Real.log 2) / 51 at hround
  have hsq := pow_le_pow_left₀ (by positivity)
    ((le_div_iff₀ (by norm_num : (0:ℝ) < 51)).mp hround) 2
  rw [Real.sq_sqrt hpos] at hsq
  have hh : (2601:ℝ) * (⌊exponent n⌋₊ : ℝ)^2 ≤ Real.log n / Real.log 2 := by
    convert hsq using 1
    ring
  have hh' := (le_div_iff₀ h2).mp hh
  have hreal : (2:ℝ)^(2601*⌊exponent n⌋₊^2) ≤ n := by
    apply (Real.log_le_log_iff (by positivity) (lt_of_lt_of_le zero_lt_one hn')).mp
    rw [Real.log_pow]
    push_cast
    exact hh'
  exact_mod_cast hreal

theorem round_rate {n t : ℕ} (cost : 2^⌊exponent n⌋₊ * t ≤ n^3) :
    (t:ℝ) ≤ 2 * (n:ℝ)^3 * (2:ℝ)^(-exponent n) := by
  have c : (2:ℝ)^⌊exponent n⌋₊ * (t:ℝ) ≤ (n:ℝ)^3 := by exact_mod_cast cost
  have le := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (Nat.lt_floor_add_one (exponent n)).le
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one, Real.rpow_natCast] at le
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  apply (le_mul_inv_iff₀ (by positivity)).mpr
  calc
    _ ≤ (t:ℝ) * ((2:ℝ)^⌊exponent n⌋₊ * 2) := mul_le_mul_of_nonneg_left le (by positivity)
    _ = 2 * ((2:ℝ)^⌊exponent n⌋₊ * (t:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left c (by norm_num)

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q]
    {δ : A → Q → Q} {k n H : ℕ}

theorem graph_rate (nq : n = Fintype.card Q) (hn : 1 ≤ n)
    (tr : Trades δ k H) (hh : H ≤ n) (hd : 21 ≤ ⌊exponent n⌋₊)
    (dim : k + 1 ≤ 2^⌊exponent n⌋₊) :
    ∃ u : List A, (∀ v : List A, (out δ u).card ≤ (out δ v).card) ∧
      (u.length:ℝ) ≤ 2 * (n:ℝ)^3 * (2:ℝ)^(-exponent n) := by
  obtain ⟨u, h, fee⟩ := graph_minimum nq tr hh hd (affordable hn) dim
  exact ⟨u, h, round_rate fee⟩

theorem commutator_rate (nq : n = Fintype.card Q) (hn : 1 ≤ n)
    (br : ∀ a b : A, Module.finrank ℝ (LinearMap.range
      ((pull δ [a]).comp (pull δ [b]) - (pull δ [b]).comp (pull δ [a]))) ≤ k)
    (hd : 21 ≤ ⌊exponent n⌋₊) (dim : k+1 ≤ 2^⌊exponent n⌋₊) :
    ∃ u : List A, (∀ v : List A, (out δ u).card ≤ (out δ v).card) ∧
      (u.length:ℝ) ≤ 2 * (n:ℝ)^3 * (2:ℝ)^(-exponent n) := by
  obtain ⟨u, h, fee⟩ := commutator_minimum nq br hd (affordable hn) dim
  exact ⟨u, h, round_rate fee⟩

#print axioms graph_rate
#print axioms commutator_rate

end Cerny188.Rates
