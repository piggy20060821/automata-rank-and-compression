/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import LocalEvents

/-!
# A conditional two-point estimate for bounded changes
-/

@[expose] public section

noncomputable section

namespace Cerny195
namespace Binary

open Finset Cerny104 Cerny105
open scoped Classical

variable {p x y c : ℝ}

theorem unit_exp (hx : |x| ≤ c) (hc : c ≤ 1) :
    Real.exp x ≤ 1 + x + c^2 := by
  have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hx.trans hc))).2
  have sq : x^2 ≤ c^2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg _) hx _
  linarith only [h,sq]

theorem two_point (hp : Coin p) (gap : |x-y| ≤ c) (hc : c ≤ 1) :
    p * Real.exp x + (1-p) * Real.exp y ≤ Real.exp (p*x+(1-p)*y+c^2) := by
  let z := p*x + (1-p)*y
  have nn := hp.nn
  have le := hp.up
  have qp : 0 ≤ 1-p := by linarith
  have hi : |x-z| ≤ c := by
    rw [show x-z = (1-p)*(x-y) by unfold z; ring,abs_mul,abs_of_nonneg qp]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith : 1-p ≤ 1)).trans gap
  have lo : |y-z| ≤ c := by
    rw [show y-z = p*(y-x) by unfold z; ring,abs_mul,abs_of_nonneg nn,abs_sub_comm y x]
    exact (mul_le_of_le_one_left (abs_nonneg _) le).trans gap
  have bound : p * Real.exp (x-z) + (1-p) * Real.exp (y-z) ≤ Real.exp (c^2) := by
    refine (add_le_add (mul_le_mul_of_nonneg_left (unit_exp hi hc) nn)
      (mul_le_mul_of_nonneg_left (unit_exp lo hc) qp)).trans ?_
    unfold z
    linarith only [Real.add_one_le_exp (c^2)]
  have scaled := mul_le_mul_of_nonneg_right bound (Real.exp_pos z).le
  rw [add_mul,mul_assoc,mul_assoc (1-p),← Real.exp_add,← Real.exp_add,← Real.exp_add,
    sub_add_cancel,sub_add_cancel,add_comm (c^2)] at scaled
  exact scaled

variable {V : Type*} [DecidableEq V] {f : Finset V → ℝ} {b : ℝ}

def Changes (f : Finset V → ℝ) (b : ℝ) :=
  ∀ x A, |f (insert x A) - f A| ≤ b

theorem Changes.averaged (h : Changes f b) (hp : Coin p) (xs : List V) :
    Changes (event p xs f) b := by
  induction xs with
  | nil => exact h
  | cons y ys ih =>
    intro x A
    rw [event,event,insert_comm]
    obtain ⟨e,g⟩ := abs_le.mp (ih x (insert y A))
    obtain ⟨l,r⟩ := abs_le.mp (ih x A)
    have nn := hp.nn
    have qp := sub_nonneg.mpr hp.up
    apply abs_le.mpr
    constructor
    · linarith only [mul_le_mul_of_nonneg_left e nn,mul_le_mul_of_nonneg_left l qp]
    linarith only [mul_le_mul_of_nonneg_left g nn,mul_le_mul_of_nonneg_left r qp]

theorem Changes.exponential (h : Changes f b) (hp : Coin p)
    {t : ℝ} (tp : 0 ≤ t) (cut : t*b ≤ 1) (xs : List V) (A : Finset V) :
    event p xs (fun D ↦ Real.exp (-t * f D)) A ≤
      Real.exp (-t * event p xs f A + xs.length * (t*b)^2) := by
  induction xs generalizing A with
  | nil => simp [event]
  | cons y ys ih =>
    let g := event p ys f
    let u := (ys.length:ℝ) * (t*b)^2
    have bd : |(-t*g (insert y A)+u) - (-t*g A+u)| ≤ t*b := by
      rw [add_sub_add_right_eq_sub,← mul_sub,abs_mul,abs_neg,abs_of_nonneg tp]
      exact mul_le_mul_of_nonneg_left (h.averaged hp ys y A) tp
    rw [event,event,List.length_cons,Nat.cast_add,Nat.cast_one]
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih _) hp.nn)
      (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr hp.up))).trans
      ((two_point hp bd cut).trans_eq ?_)
    unfold g u
    congr 1
    ring

end Binary
end Cerny195
