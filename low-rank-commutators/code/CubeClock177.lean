/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import BandChoice177

/-!
# Fixed-denominator prices and arbitrarily small normalized clocks
-/

@[expose] public section

noncomputable section

namespace Cerny177.Short

open Finset Cerny104 Cerny105 Cerny110 Cerny171 Cerny173 Cerny173.Scale Cerny176.Traces
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w : List A} {c x b E : ℝ} {a i j k d h m n r K L U V W T B : ℕ}

theorem cubed (pn : 0 < n) : n ≤ n^3 := by
  have low : 1 ≤ n^2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [show 3 = 2+1 by rfl,pow_succ]
  exact le_mul_of_one_le_left (Nat.zero_le _) low

theorem floor_clock (pk : 0 < K) (kn : K ≤ n) :
    n^3 ≤ 2*K*(n^3/K) := by
  have pos : 0 < n^3/K := Nat.div_pos (kn.trans (cubed (pk.trans_le kn))) pk
  have ample : K ≤ K*(n^3/K) := le_mul_of_one_le_right (Nat.zero_le _) pos
  have eq := Nat.div_add_mod (n^3) K
  have lim := Nat.mod_lt (n^3) pk
  rw [Nat.mul_assoc]
  omega

theorem low_cost (pk : 0 < K) (kn : K ≤ n)
    (y : c ≤ (n:ℝ)^2 / ((16*K : ℕ) : ℝ)) :
    c ≤ (n:ℝ)^2 ∧ 8*c*n ≤ ((n^3/K:ℕ):ℝ) := by
  have po : 0 < (K:ℝ) := Nat.cast_pos.mpr pk
  have size : (1:ℝ) ≤ ((16*K:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 16*K by omega)
  refine ⟨y.trans (div_le_self (sq_nonneg _) size),?_⟩
  have charge := (le_div_iff₀ (lt_of_lt_of_le zero_lt_one size)).mp y
  push_cast at charge
  have clock : (n:ℝ)^3 ≤ 2*K*((n^3/K:ℕ):ℝ) := by exact_mod_cast floor_clock pk kn
  apply le_of_mul_le_mul_left _ (show 0 < 2*(K:ℝ) by positivity)
  linarith only [mul_le_mul_of_nonneg_right charge (Nat.cast_nonneg n),clock]

theorem choose_short (nq : n = Fintype.card Q)
    (pk : 0 < k) (large : k*4^k ≤ h) (hn : h ≤ n) :
    ∃ U, n^3/h ≤ U ∧ n^2 ≤ U ∧ k*U ≤ n^3 ∧
      k*(best δ U-best δ (2*U+2*n^2)) ≤ n := by
  have ph : 0 < h := (show 0 < k*4^k by positivity).trans_le large
  have low : n^2 ≤ n^3/h := by
    apply (Nat.le_div_iff_mul_le ph).mpr
    rw [show n^3=n^2*n by ring]; exact Nat.mul_le_mul_left (n^2) hn
  have cap : best δ (n^3/h) ≤ n := (best_bound ..).trans nq.ge
  obtain ⟨U,au,cost,drop⟩ := small_doubling cap low pk
  refine ⟨U,au,low.trans au,?_,drop⟩
  exact (Nat.mul_le_mul_left k cost).trans (by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ large).trans (Nat.mul_div_le _ _))

theorem tiny_time (pc : c ≤ (n:ℝ)^2) (low : 11*j ≤ k) (early : k*U ≤ n^3)
    (small : k*(best δ U - best δ (2*U+2*n^2)) ≤ n)
    (bill : (m:ℝ) ≤ 7*U + 4*c*((best δ U:ℝ)-best δ (2*U+2*n^2))) :
    j*m ≤ n^3 := by
  let e := best δ U - best δ (2*U+2*n^2)
  rw [← Nat.cast_sub (best_anti δ (show U ≤ 2*U+2*n^2 by omega))] at bill
  change (m:ℝ) ≤ 7*U + 4*c*e at bill
  have charge : m ≤ 7*U+4*n^2*e := by
    have bound := mul_le_mul_of_nonneg_right pc (Nat.cast_nonneg e)
    exact_mod_cast (show (m:ℝ) ≤ 7*U+4*(n:ℝ)^2*e by linarith only [bill,bound])
  have path : 11*(j*m) ≤ 11*n^3 := by
    calc
      _ = (11*j)*m := by ring
      _ ≤ k*(7*U+4*n^2*e) := Nat.mul_le_mul low charge
      _ = 7*(k*U)+4*n^2*(k*e) := by ring
      _ ≤ 7*n^3+4*n^2*n := Nat.add_le_add (Nat.mul_le_mul_left _ early) (Nat.mul_le_mul_left _ small)
      _ = _ := by ring
  omega

#print axioms low_cost
#print axioms choose_short
#print axioms tiny_time

end Cerny177.Short
