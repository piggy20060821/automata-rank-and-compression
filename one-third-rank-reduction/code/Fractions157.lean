/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Fibres157

/-!
# Integer estimates for the frame and matching budgets
-/

@[expose] public section

noncomputable section

namespace Cerny157

namespace Size

open Finset Cerny149 Cerny156.Rigid Cerny156.Crossing
variable {n m k l i j r h e b c y a d z s t u v g U K R P V ρ : ℕ}

def blocks (n d : ℕ) := n/d+1

theorem blocks_pos (n d : ℕ) : 0 < blocks n d := Nat.succ_pos _

theorem lower (pos : 0 < d) : n < d * blocks n d :=
  Nat.lt_mul_div_succ _ pos

theorem upper (big : d ≤ n) : d * blocks n d ≤ 2*n := by
  unfold blocks
  rw [Nat.mul_add,Nat.mul_one]
  have := Nat.mul_div_le n d
  omega

theorem inferior (p : 0 < d) (big : d ≤ n) : n ≤ n^2/d := by
  apply (Nat.le_div_iff_mul_le p).mpr
  rw [sq]
  exact Nat.mul_le_mul_left _ big

theorem square_power (h : 4 ≤ m) : m^2 ≤ 2^m := by
  induction m, h using Nat.le_induction with
  | base => decide
  | succ m h ih =>
    rw [pow_succ 2]
    nlinarith

theorem logarithm (p : 0 < c) (a : 4 ≤ c) (big : c*c ≤ n) :
    n < 2^blocks n c := by
  have q : c ≤ n/c := (Nat.le_div_iff_mul_le p).mpr big
  have b : c ≤ blocks n c := q.trans (Nat.le_succ _)
  refine (lower p).trans_le ?_
  have := square_power (a.trans b)
  rw [sq] at this
  exact (Nat.mul_le_mul_right _ b).trans this

theorem tune (hd : 0 < d) :
    ∃ y : ℕ, 0 < y ∧ 2 < gain d * y := by
  obtain ⟨y,hy⟩ := exists_nat_gt (2 / gain d)
  have z := (div_lt_iff₀ (gain_pos hd)).mp hy
  rw [mul_comm] at z
  exact ⟨y,by by_contra! h; norm_num [Nat.eq_zero_of_le_zero h] at z,z⟩

theorem thin (p : 0 < y) (low : 2 < gain d * y) (big : y ≤ n) :
    ((n * blocks n y : ℕ) : ℝ) < gain d * (n:ℝ)^2 := by
  have pn : 0 < (n:ℝ) := by exact_mod_cast p.trans_le big
  have py : 0 < (y:ℝ) := by exact_mod_cast p
  have loss : (y:ℝ) * blocks n y ≤ 2*n := by exact_mod_cast upper big
  push_cast
  apply lt_of_mul_lt_mul_left _ py.le
  calc
    _ = (y*blocks n y:ℝ) * n := by ring
    _ ≤ (2*n:ℝ)*n := mul_le_mul_of_nonneg_right loss pn.le
    _ = (2:ℝ)*n^2 := by ring
    _ < gain d * y * (n:ℝ)^2 := mul_lt_mul_of_pos_right low (by positivity)
    _ = _ := by ring

theorem frame_bill (pd : 0 < d) (py : 0 < y) (rate : 2*d*y ≤ t)
    (nt : n ≤ n^2/t) : (n^2/t+n)*n ≤ n*blocks n d*blocks n y := by
  have b := Nat.mul_le_mul (lower (n:=n) pd).le (lower (n:=n) py).le
  have a : (n^2/t+n)*(d*y) ≤ blocks n d*blocks n y*(d*y) := by
    calc
      _ ≤ (n^2/t+n^2/t)*(d*y) := Nat.mul_le_mul_right _ (Nat.add_le_add_left nt _)
      _ = (n^2/t)*(2*d*y) := by ring
      _ ≤ n^2/t*t := Nat.mul_le_mul_left _ rate
      _ ≤ n^2 := Nat.div_mul_le_self ..
      _ ≤ _ := by rw [sq]; exact b.trans (by apply le_of_eq;ring)
  rw [Nat.mul_comm _ n,Nat.mul_assoc n]
  exact Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_right a (Nat.mul_pos pd py))

#print axioms frame_bill
#print axioms thin

end Size

end Cerny157
