/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import TinyTail178

/-!
# Discounted peaks can be increased despite the price of routing
-/

@[expose] public section

noncomputable section

namespace Cerny178.Peak

open Finset
open scoped Classical

open Cerny104 Cerny105 Cerny110 Cerny123 Cerny124

open Cerny177 Cerny177.Waves
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y z i j : Q} {b : A} {u v w t p : List A} {B : Finset Q}
    {x β r e : ℝ} {f g : Q → ℝ} {K L H M n h : ℕ}

/-- One discount parameter is shared by all columns and all routing choices. -/
def rate (H n : ℕ) : ℝ := 1-1/(2*H*n:ℝ)

theorem discount (pk : 1 ≤ K) (pn : 0 < n) (budget : 4*K*(K+1) ≤ H) :
    8*(K:ℝ) * (1-(rate H n)^((K+1)*n)) ≤ 1 := by
  let a : ℝ := 1/(2*H*n)
  have h : 1 ≤ H := le_trans (Nat.mul_pos (Nat.mul_pos (by decide) pk) (Nat.succ_pos _)) budget
  have pa : 0 < (2:ℝ)*H*n := by positivity
  have cost : 2*H*n*a = 1 := mul_one_div_cancel pa.ne'
  have p : 0 < 1-a := (good_discount pn h).1
  have b := one_add_mul_le_pow (a := -a) (by linarith) ((K+1)*n)
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,← sub_eq_add_neg] at b
  have bound : 4*(K:ℝ)*(K+1) ≤ H := by exact_mod_cast budget
  have pa' : 0 ≤ a := (one_div_pos.mpr pa).le
  change 8*(K:ℝ)*(1-(1-a)^((K+1)*n)) ≤ 1
  have b' := mul_le_mul_of_nonneg_left b (show (0:ℝ) ≤ 8*K by positivity)
  have c := mul_le_mul_of_nonneg_right bound (mul_nonneg (Nat.cast_nonneg n) pa')
  linarith only [b',c,cost]

theorem growth {D X U V Y : ℝ} (pk : 1 ≤ K) (pb : 0 < β)
    (disc : 8*(K:ℝ)*(1-D) ≤ 1) (px : β ≤ X)
    (before : D*X ≤ U) (other : U ≤ β/4 + K*V) (after : D*(U+V) ≤ Y) :
    X + β/(8*K) ≤ Y := by
  have k : (1:ℝ) ≤ K := by exact_mod_cast pk
  have pd : 3/4 ≤ D := by nlinarith
  have px' : 0 ≤ X := pb.le.trans px
  have u : 3/4*X ≤ U := (mul_le_mul_of_nonneg_right pd px').trans before
  have v : X/2 ≤ K*V := by linarith
  have l : 8*(K:ℝ)*((1-D)*X) ≤ X := by
    rw [← mul_assoc]
    exact mul_le_of_le_one_left px' disc
  have l' : 8*(K:ℝ)*(X-D*U) ≤ 2*X := by
    have h : X-D*U ≤ 2*((1-D)*X) := by
      nlinarith only [mul_le_mul_of_nonneg_left before (show 0 ≤ D by linarith),
        mul_nonneg (sq_nonneg (1-D)) px']
    linarith only [mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 8*K by positivity),l]
  have q : 3*X ≤ 8*(K:ℝ)*(D*V) := by
    nlinarith only [v,mul_le_mul_of_nonneg_right pd (show 0 ≤ (K:ℝ)*V by linarith)]
  have paid : 8*(K:ℝ)*(Y-X) ≥ β := by
    linarith only [mul_le_mul_of_nonneg_left after (show (0:ℝ) ≤ 8*K by positivity),
      l',q,px]
  rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ (by positivity),mul_comm]
  exact paid

#print axioms growth

end Cerny178.Peak
