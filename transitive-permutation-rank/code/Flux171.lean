/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# A price for a label that disappears from a suffix image
-/

@[expose] public section

noncomputable section

namespace Cerny171

open Finset
open scoped Classical

variable {Q : Type*} [Fintype Q] {U V Z : Finset Q} {F : Q → Finset Q}
    {f g h r : Q → ℝ} {a b c d m p q r₀ x y ε : ℝ} {n k t j : ℕ}

def sq (f : Q → ℝ) := ∑ y, (f y)^2

def blend (p : ℝ) (f g : Q → ℝ) : Q → ℝ := fun y ↦ (1-p) * f y + p * g y

def flux (F : Q → Finset Q) (f : Q → ℝ) (y : Q) := ∑ x ∈ F y, f x

omit [Fintype Q] in
theorem flux_blend (F : Q → Finset Q) (f g : Q → ℝ) (y : Q) (p : ℝ) :
    flux F (blend p f g) y = (1-p)*flux F f y + p*flux F g y := by
  simp only [flux,blend,sum_add_distrib,mul_sum]

theorem flux_shift (F : Q → Finset Q) (f g : Q → ℝ) (y : Q) :
    flux F g y - flux F f y ≤ ∑ x, |g x - f x| := by
  rw [flux,flux,← sum_sub_distrib]
  exact (sum_le_sum (s:=F y) fun i _ ↦ le_abs_self (g i - f i)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ abs_nonneg _))

theorem sq_ge (f : Q → ℝ) : 0 ≤ sq f := sum_nonneg fun _ _ ↦ sq_nonneg _

theorem sq_le (u : 0 ≤ f) (l : ∀ y, f y ≤ 1) : sq f ≤ Fintype.card Q := by
  have z := sum_le_card_nsmul (univ : Finset Q) (fun y ↦ f y ^ 2) (1:ℝ)
    fun y _ ↦ by nlinarith [show 0 ≤ f y from u y,l y]
  simpa only [sq,nsmul_eq_mul,mul_one,card_univ] using z

omit [Fintype Q] in
theorem scalar_loss (x : ℝ) (_pa : 0 ≤ a) (pb : 0 ≤ b) (cap : a^2*b ≤ d) :
    b*(a*|x|) ≤ b + d*x^2 := by
  have e : a*|x| ≤ 1 + a^2*x^2 := by
    calc
      _ ≤ 1 + (a*|x|)^2 := by nlinarith [sq_nonneg (a*|x|-1)]
      _ = _ := by rw [mul_pow,sq_abs]
  have z := mul_le_mul_of_nonneg_left e pb
  have t := mul_le_mul_of_nonneg_right cap (sq_nonneg x)
  linarith

theorem priced_loss (f g : Q → ℝ) (pa : 0 ≤ a) (pb : 0 ≤ b)
    (cap : a^2*b ≤ Fintype.card Q) :
    b*(a*(∑ x, |g x-f x|)) ≤ b*Fintype.card Q +
      Fintype.card Q * sq (fun x ↦ g x-f x) := by
  have e := sum_le_sum (s:=univ) (fun x _ ↦ scalar_loss (g x - f x) pa pb cap)
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at e
  simpa only [sq,mul_comm b (Fintype.card Q : ℝ)] using e

end Cerny171
