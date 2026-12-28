/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import GateWaves177
public import Mathlib.Algebra.Order.Ring.Pow

/-!
# A numerical lower bound using a rational discount
-/

@[expose] public section

noncomputable section

namespace Cerny177.Waves

open Finset
open scoped Classical

open Cerny104 Cerny105 Cerny110 Cerny123 Cerny124

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w t : List A} {b : A} {y z p q : Q} {f : Q → ℝ} {h : Q → Q} {P : Finset ℕ}
    {r e x β : ℝ} {L : ℕ}

variable {n H : ℕ}

theorem good_discount (pos : 0 < n) (one : 1 ≤ H) :
    0 < (1:ℝ) - 1/(2*H*n) ∧ (1:ℝ) - 1/(2*H*n) < 1 := by
  have t : (1:ℝ) ≤ (H:ℝ)*n := by exact_mod_cast Nat.mul_pos one pos
  have p : 0 < (2:ℝ)*H*n := by linarith
  exact ⟨sub_pos.mpr ((div_lt_one p).mpr (by linarith)), sub_lt_self _ (one_div_pos.mpr p)⟩

theorem rational_price (pos : 0 < n) (one : 1 ≤ H) (budget : L ≤ H*n)
    (price : β^2 * (1 - (1 - 1/(2*H*n:ℝ))^2) *
      ((1 - 1/(2*H*n:ℝ))^L)^2 ≤ 4*e^2) :
    β^2 ≤ 32*H*n*e^2 := by
  let a : ℝ := 1/(2*H*n)
  have pa : 0 < (2:ℝ)*H*n := by positivity
  have cost : 2*H*n*a = 1 := mul_one_div_cancel pa.ne'
  obtain ⟨p,t⟩ := good_discount pos one
  change 0 < 1-a at p
  change 1-a < 1 at t
  have early : (1:ℝ)/2 ≤ (1-a)^L := by
    apply le_trans _ (pow_le_pow_of_le_one p.le t.le budget)
    have k := one_add_mul_le_pow (a := -a) (by linarith) (H*n)
    rw [Nat.cast_mul, ← sub_eq_add_neg] at k
    linarith
  have payment : β^2 * a * (1/2)^2 ≤ 4*e^2 := by
    apply le_trans _ price
    apply mul_le_mul _ (pow_le_pow_left₀ (by norm_num) early 2) (sq_nonneg _)
    · exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (pow_le_one₀ p.le t.le))
    exact mul_le_mul_of_nonneg_left (show a ≤ 1 - (1-a)^2 by nlinarith) (sq_nonneg _)
  have paid := mul_le_mul_of_nonneg_left payment pa.le
  linear_combination 4 * paid - β^2 * cost

/-- An exposed b-branch and a connected pair orbit, with a linear total
horizon, force an error at least proportional to the reciprocal square root. -/
theorem gate_scale (c : Cerny125.Gate δ w b P p q) (sc : TransitiveAction δ)
    (edges : Links δ p q) (nn : 0 ≤ f) (pb : 0 ≤ β)
    (mass_floor : β * Fintype.card Q ≤ mass f)
    (s : Silent δ v y f x (1 - 1/(2*H*n:ℝ)) e)
    (on : ∃ z, run δ v z = y) (off : ∃ z, run δ v z ≠ y)
    (size : Fintype.card Q = n) (pos : 0 < n) (one : 1 ≤ H)
    (budget : 2*(∑ d ∈ P,d) + 2*n + w.length ≤ H*n) :
    β^2 ≤ 32*H*n*e^2 := by
  obtain ⟨hr,hu⟩ := good_discount pos one
  have p := gate c sc edges nn pb mass_floor s hr hu on off
  rw [size] at p
  exact rational_price pos one budget p

#print axioms gate_scale

end Cerny177.Waves
