/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Proportion195

/-!
# The correction for a fibre that already had one member
-/

@[expose] public section

noncomputable section

namespace Cerny195

open Finset Cerny104 Cerny105 Cerny137
open scoped Classical

namespace Play

universe uQ uA uI uJ
variable {Q : Type uQ} {A : Type uA} {I : Type uI} {J : Type uJ}
    [DecidableEq Q] [Fintype I] [Fintype J]
    {δ : A → Q → Q} {u v w a : List A} {P R S T : Finset Q} {x y : Q}
    {γ t b c h : ℝ} {p : I → ℝ} {Y : I → Finset Q} {W : I → List A}

variable {x₀ y₀ : ℝ} {k : ℕ}

theorem increment_pow (xp : 0 ≤ x₀) (xy : x₀ ≤ y₀)
    (yu : y₀ ≤ 1) (hk : 2 ≤ k) :
    y₀^k ≤ x₀^k + (k:ℝ)*y₀*(y₀-x₀) := by
  have ky : 0 ≤ y₀ := xp.trans xy
  induction k, hk using Nat.le_induction with
  | base =>
    push_cast
    nlinarith only [sq_nonneg (y₀-x₀)]
  | succ k hk ih =>
    have pl : x₀^k ≤ y₀ := by
      calc x₀^k ≤ x₀^1 := pow_le_pow_of_le_one xp (xy.trans yu) (by omega)
           _ ≤ y₀ := by simpa using xy
    rw [pow_succ,pow_succ,Nat.cast_succ]
    have e := mul_le_mul_of_nonneg_right ih ky
    have a := mul_le_of_le_one_left (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) ky)
      (sub_nonneg.mpr xy)) yu
    have b := mul_le_mul_of_nonneg_right pl (sub_nonneg.mpr xy)
    linarith only [e,a,b]

theorem increment_binomial {s r : ℕ} (hk : 2 ≤ k) (rp : 0 < r)
    (rs : r < s) (big : k ≤ s-r+1) :
    ((s-r+1).choose k : ℝ) / s.choose k ≤
      (1-(r:ℝ)/s)^k + 2*k*((1:ℝ)/r-1/s) := by
  have sr : (r:ℝ) < s := by exact_mod_cast rs
  have pr : (0:ℝ) < r := by exact_mod_cast rp
  have ps := pr.trans sr
  have b := binomial_price big (by omega : s-r+1 ≤ s) (by omega)
  rw [Nat.cast_add,Nat.cast_sub rs.le,Nat.cast_one] at b
  have xx : 0 ≤ 1 - (r:ℝ)/s := sub_nonneg.mpr ((div_le_one ps).mpr sr.le)
  have eq : ((s:ℝ)-r+1)/s = 1 - (r:ℝ)/s + 1/s := by field_simp
  have yu : ((s:ℝ)-r+1)/s ≤ 1 := (div_le_one ps).mpr (by
    linarith only [show (1:ℝ) ≤ r by exact_mod_cast rp])
  have xy : 1-(r:ℝ)/s ≤ (s-r+1:ℝ)/s := eq.symm ▸ le_add_of_nonneg_right (by positivity)
  refine b.trans ((increment_pow xx xy yu hk).trans (add_le_add le_rfl ?_))
  rw [eq,add_sub_cancel_left]
  have one : (1:ℝ)/s ≤ 1-(r:ℝ)/s := by
    rw [le_sub_iff_add_le,← add_div,div_le_one ps]
    exact_mod_cast (by omega : 1+r ≤ s)
  have sm : (1:ℝ)/s ≤ 1/(r:ℝ) := one_div_le_one_div_of_le pr sr.le
  calc
    _ ≤ (k:ℝ)*((1-r/s:ℝ)+(1-r/s:ℝ))*(1/r) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl one)
        (Nat.cast_nonneg k)) sm (by positivity) (by positivity)
    _ = _ := by field_simp; ring

#print axioms increment_binomial

end Play

end Cerny195
