/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import Subpower

/-!
# Odd moduli and a helper chain giving every sufficiently large order
-/

@[expose] public section

noncomputable section

namespace Cerny195
namespace Limit

open Finset Cerny104 Cerny105
open scoped Classical

open Filter Topology Real Binary Play

variable {n : ℕ} {a : ℝ}

def modulus (a : ℝ) (n : ℕ) : ℕ := 2*⌈(n:ℝ)^a⌉₊+1

def slack (a : ℝ) (n : ℕ) := n - modulus a n * delay n

theorem modulus_bounds (ha : 0 < a) (hn : 1 ≤ n) :
    (n:ℝ)^a + 1 ≤ modulus a n ∧ (modulus a n:ℝ) ≤ 5*(n:ℝ)^a := by
  have e : 1 ≤ (n:ℝ)^a := one_le_rpow (by exact_mod_cast hn) ha.le
  have lo := Nat.le_ceil ((n:ℝ)^a)
  have hi := Nat.ceil_lt_add_one (show 0 ≤ (n:ℝ)^a by positivity)
  unfold modulus
  push_cast
  constructor <;> linarith only [e,lo,hi]

theorem have_room (ha : 0 < a) (au : a < 1) :
    ∀ᶠ n : ℕ in atTop, modulus a n * delay n + (width n + 3) ≤ n := by
  have bound := ((Slow.literal 5).mul delay_slow).add (width_slow.add (Slow.literal 3))
  filter_upwards [eventually_ge_atTop (1:ℕ),bound.below (sub_pos.mpr au)] with n hn h
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have e : 1 ≤ (n:ℝ)^a := one_le_rpow (by exact_mod_cast hn) ha.le
  rw [Real.rpow_sub hn',Real.rpow_one,lt_div_iff₀ (by positivity)] at h
  have cap := (modulus_bounds ha hn).2
  have fit : (modulus a n:ℝ)*delay n + ((width n:ℝ)+3) ≤ n := by
    have grow := le_mul_of_one_le_right (show 0 ≤ (width n:ℝ)+3 by positivity) e
    linarith only [h,grow,mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg (α:=ℝ) (delay n))]
  exact_mod_cast fit

theorem long_delay (n : ℕ) : width n < delay n := by
  unfold delay
  nlinarith

theorem full_shape (ha : 0 < a) (au : a < 1) :
    ∀ᶠ n : ℕ in atTop, modulus a n ≤ n ∧
      ∀ k : ℕ, 2 ≤ k → (k:ℝ) ≤ (n:ℝ)^a →
        Shape n (modulus a n) (width n) (delay n) (slack a n) k := by
  filter_upwards [eventually_ge_atTop (1:ℕ),have_room ha au] with n hn room
  have dl := long_delay n
  have le : modulus a n ≤ n := by
    have b : modulus a n ≤ modulus a n * delay n :=
      Nat.le_mul_of_pos_right (modulus a n) (by omega)
    omega
  refine ⟨le,?_⟩
  intro k hk kr
  have lb := (modulus_bounds ha hn).1
  refine ⟨?_,Nat.coprime_two_left.mpr ⟨_,rfl⟩,le.trans (width_bits hn),dl,?_,?_,hk⟩
  · unfold slack
    omega
  · unfold slack
    omega
  exact_mod_cast (show (k:ℝ) ≤ modulus a n by linarith only [lb,kr])

theorem modulus_top (ha : 0 < a) :
    Tendsto (fun n ↦ (modulus a n:ℝ)) atTop atTop :=
  tendsto_atTop_mono' _ (by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have h := (modulus_bounds ha hn).1
    exact (le_add_of_nonneg_right zero_le_one).trans h) (pow_top ha)

end Limit
end Cerny195
