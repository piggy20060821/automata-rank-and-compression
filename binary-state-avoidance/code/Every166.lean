/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Lottery166
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt

/-!
# A short-history table at each sufficiently large order
-/

@[expose] public section

noncomputable section

namespace Cerny166

open Finset Pressure
open scoped Classical
variable {m V t k n h b L : ℕ}

def rootLog (n : ℕ) := (Nat.log 2 n).sqrt + 1
def horizon (n V : ℕ) := V / (64 * rootLog n)
def draws (n V : ℕ) := 8*(rootLog n * rootLog n)*horizon n V + 2

theorem log_window (p : 2 ≤ n) :
    0 < rootLog n ∧ rootLog n * rootLog n ≤ 4*Nat.log 2 n ∧
      n ≤ 2^(rootLog n * rootLog n) := by
  have q := Nat.log_pos (by decide : 1 < 2) p
  have f := Nat.sqrt_le (Nat.log 2 n)
  have g : 1 ≤ (Nat.log 2 n).sqrt := Nat.le_sqrt.mpr (by omega)
  unfold rootLog
  refine ⟨by omega,by nlinarith,?_⟩
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans
    (Nat.pow_le_pow_right (by omega) (Nat.lt_succ_sqrt _))

theorem draw_bound (u : 4 ≤ V) (p : 0 < h) (a : 64*h*t ≤ V) :
    16*fee V (8*(h*h)*t+2) t ≤ V*V := by
  by_cases z : t = 0
  · rw [z]; simp only [fee,mul_zero,zero_add,add_zero,mul_one];nlinarith
  have b : 0 < h*t := Nat.mul_pos p (by omega)
  have o : 1 ≤ h*t*(h*t) := Nat.mul_pos b b
  have j : t ≤ h*t*(h*t) := (Nat.le_mul_of_pos_left _ p).trans
    (Nat.le_mul_of_pos_right _ b)
  have c : 64*t ≤ V := (Nat.mul_le_mul_left 64
    (Nat.le_mul_of_pos_left t p)).trans (by rw [← Nat.mul_assoc];exact a)
  have e := Nat.mul_le_mul_left V c
  have d := Nat.mul_self_le_mul_self a
  unfold fee
  nlinarith

theorem room_bound (a : m ≤ 2^(h*h)) (p : 0 < h) (t : ℕ) :
    2*(20*m*m+1)^t < 2^(8*(h*h)*t+2) := by
  have o := Nat.mul_pos p p
  have e := Nat.mul_self_le_mul_self a
  have r := Nat.pow_pos (n:=h*h) (show 0 < 2 by decide)
  have b : 20*m*m+1 ≤ 2^(7*(h*h)) := by
    have g : 20*m*m+1 ≤ 2^5 * (2^(h*h)*2^(h*h)) := by nlinarith
    apply g.trans
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left b t))
  rw [← pow_mul,← pow_succ']
  exact Nat.pow_lt_pow_right (by omega) (by rw [Nat.mul_assoc,Nat.mul_assoc 8]; omega)

theorem all_orders [NeZero m] (hm : m = V*V) (u : 4 ≤ V) (p : 2 ≤ n) (b : m ≤ n) :
    ∃ (σ : Plan m V) (Y : Finset (Fin m)), 1 < Y.card ∧ Y.card ≤ draws n V+1 ∧
      Good V (horizon n V) σ.val Y := by
  obtain ⟨r,_,l⟩ := log_window p
  exact common_table (by omega) hm
    ((draw_bound u r (Nat.mul_div_le _ _)).trans hm.ge) (room_bound (b.trans l) r _)

#print axioms all_orders

end Cerny166
