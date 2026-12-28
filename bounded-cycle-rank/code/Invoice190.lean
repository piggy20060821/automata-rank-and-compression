/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Leak190

/-!
# The price of all coefficients in one comparison
-/

@[expose] public section

noncomputable section

namespace Cerny190

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny124 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Waves Cerny177.Quiet Cerny177.Short
open scoped Classical

namespace SignalTest

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q]
    {δ : A → Q → Q} {x y : Q} {u v w z : List A} {F : Finset Q}
    {I : Type} [Fintype I] {t : I → List A} {a : I → ℝ}
    {q s f : Q → ℝ} {b e r β C B : ℝ} {L H K l n : ℕ}

theorem early (pos : 0 < n) (one : 1 ≤ H) (budget : L ≤ H*n) :
    (1:ℝ)/2 ≤ (1 - 1/(2*H*n:ℝ))^L := by
  let a : ℝ := 1/(2*H*n)
  have pa : 0 < (2:ℝ)*H*n := by positivity
  have cost : 2*H*n*a = 1 := mul_one_div_cancel pa.ne'
  obtain ⟨p,h⟩ := good_discount pos one
  change 0 < 1-a at p
  change 1-a < 1 at h
  apply le_trans _ (pow_le_pow_of_le_one p.le h.le budget)
  have k := one_add_mul_le_pow (a := -a) (by linarith) (H*n)
  rw [Nat.cast_mul,← sub_eq_add_neg] at k
  linarith

theorem invoice (silent : Silent δ v y f b (1-1/(2*H*Fintype.card Q:ℝ)) e)
    (one : 1 ≤ H) (pos : 0 < Fintype.card Q)
    (budget : ∀ i, (u ++ t i).length ≤ H * Fintype.card Q)
    (zero : (∑ i, a i) = 0) :
    ∑ i, a i * act δ (u ++ t i ++ v) f y ≤ (∑ i, |a i|) * (2*e) := by
  have price (i : I) : |act δ (u ++ t i ++ v) f y - b| ≤ 2*e := by
    have d := mul_le_mul_of_nonneg_left (early pos one (budget i))
      (abs_nonneg (act δ (u ++ t i ++ v) f y - b))
    linarith only [d,silent (u ++ t i)]
  have z : ∑ i, a i * (act δ (u ++ t i ++ v) f y - b) =
      ∑ i, a i * act δ (u ++ t i ++ v) f y := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,zero,zero_mul,sub_zero]
  rw [← z,sum_mul]
  refine sum_le_sum (fun i _ ↦ le_trans (le_abs_self _) ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (price i) (abs_nonneg _)

#print axioms invoice

end SignalTest

end Cerny190
