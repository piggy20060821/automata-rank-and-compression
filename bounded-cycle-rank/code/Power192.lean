/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Pay192

/-!
# Turning the finite budget into a strict power saving
-/

@[expose] public section

noncomputable section

namespace Cerny192.Light

open Finset

variable {q n D A n₀ P w : ℕ}


/-- Bracket an integer by consecutive Dth powers with roots divisible by r. -/
theorem bracket {r b : ℕ} (hr : 0 < r) (hb : 0 < b) (pd : 1 ≤ D)
    (hn : (r*b)^D ≤ n) : ∃ s ≥ b, (r*s)^D ≤ n ∧ n ≤ (2*(r*s))^D := by
  let good (s : ℕ) := (r*s)^D ≤ n
  have dec : DecidablePred good := fun _ ↦ inferInstanceAs (Decidable (_ ≤ n))
  let s := Nat.findGreatest good n
  have le (a : ℕ) : a ≤ (r*a)^D :=
    (Nat.le_mul_of_pos_left a hr).trans (Nat.le_self_pow (by omega) (r*a))
  have bn := (le b).trans hn
  have bs : b ≤ s := Nat.le_findGreatest (P := good) bn hn
  have st : good s := Nat.findGreatest_spec (P := good) bn hn
  have next : n < (r*(s+1))^D := by
    by_contra! hs
    exact Nat.findGreatest_is_greatest (P := good) (Nat.lt_succ_self s)
      ((le (s+1)).trans hs) hs
  refine ⟨s,bs,st,next.le.trans (Nat.pow_le_pow_left ?_ D)⟩
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left r (by omega)

/-- Powers dominate the list parameters for sufficiently large n. The choice
of the bit parameter t is a multiple of D+1, avoiding real logarithms. -/
theorem parameters_aux (hq : 1 ≤ q) (pd : 1 ≤ D) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ t A : ℕ, 1 ≤ t ∧ 16*q*(t+1) ≤ A ∧
      A^D ≤ n ∧ 2*q^2*n ≤ 2^t ∧ n ≤ (2*A)^D := by
  let r := 32*q*(D+1)
  let b := 2*q^2*(2*r)^D
  have hr : 0 < r := by dsimp only [r]; positivity
  have hb : 0 < b := by dsimp only [b]; positivity
  refine ⟨(r*b)^D,fun n hn ↦ ?_⟩
  obtain ⟨s,bs,height,scale⟩ := bracket hr hb pd hn
  have ps : 0 < s := hb.trans_le bs
  have pt : 0 < (D+1)*s := by positivity
  refine ⟨(D+1)*s,r*s,pt,?_,height,?_,scale⟩
  · calc
      _ ≤ 16*q*(2*((D+1)*s)) := Nat.mul_le_mul_left _ (by omega)
      _ = r*s := by dsimp only [r]; ring
  · calc
      2*q^2*n ≤ 2*q^2*(2*(r*s))^D := Nat.mul_le_mul_left _ scale
      _ = b*s^D := by dsimp only [b]; rw [← mul_assoc 2 r s, mul_pow]; ring
      _ ≤ s*s^D := Nat.mul_le_mul_right _ bs
      _ = s^(D+1) := by rw [pow_succ']
      _ ≤ (2^s)^(D+1) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2^((D+1)*s) := by rw [← pow_mul, mul_comm]

/-- The extra power of A leaves the same parameters available on every
terminal component of size at least A raised to (8*q)^(q+1). -/
theorem parameters (hq : 1 ≤ q) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ t A : ℕ, 1 ≤ t ∧ 16*q*(t+1) ≤ A ∧
      A^((8*q)^(q+1)+1) ≤ n ∧ 2*q^2*n ≤ 2^t ∧ n ≤ (2*A)^((8*q)^(q+1)+1) :=
  parameters_aux hq (Nat.succ_pos _)


/-- For a small terminal component, cubic time also fits into the allocated share. -/
theorem small_share {m : ℕ} (mn : m ≤ n) (tiny : A*m ≤ n) (time : w ≤ m^3) :
    A*w ≤ m*n^2 := by
  calc
    A*w ≤ A*m^3 := Nat.mul_le_mul_left _ time
    _ = m*(A*m)*m := by ring
    _ ≤ m*n*n := Nat.mul_le_mul (Nat.mul_le_mul_left _ tiny) mn
    _ = m*n^2 := by ring

/-- The large terminal components meet the finite lower size cutoff. -/
theorem large_share {m : ℕ} (scale : A^(D+1) ≤ n) (large : n < A*m) :
    A^D ≤ m := by
  rw [pow_succ'] at scale
  exact (Nat.lt_of_mul_lt_mul_left (scale.trans_lt large)).le

/-- The power estimate from a budget multiplied by A. -/
theorem power_large (pd : 1 ≤ D) (pn : 1 ≤ n) (scale : n ≤ (2*A)^D)
    (time : A*w ≤ P*n^3) : w^D ≤ (2*P)^D*n^(3*D-1) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n from pn)
  calc
    w^D*n ≤ w^D*(2*A)^D := Nat.mul_le_mul_left _ scale
    _ = (2*(A*w))^D := by rw [← mul_pow, mul_comm w, mul_assoc]
    _ ≤ (2*(P*n^3))^D := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ time) D
    _ = (2*P)^D * n^(3*D) := by rw [← mul_assoc, mul_pow, pow_mul]
    _ = (2*P)^D * n^(3*D-1) * n := by
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 3*D)]

/-- Absorb a bounded initial range without requiring a large base. -/
theorem power_small (pd : 1 ≤ D) (bound : n ≤ n₀) (time : w ≤ n^3) :
    w^D ≤ n₀^D*n^(3*D-1) := by
  calc
    w^D ≤ (n^3)^D := Nat.pow_le_pow_left time D
    _ = n*n^(3*D-1) := by
      rw [← pow_mul, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 3*D)]
    _ ≤ _ := Nat.mul_le_mul_right _ (bound.trans (Nat.le_self_pow (by omega) _))

/-- A common constant for the large and small ranges, uniformly in P. -/
theorem power_cases (pd : 1 ≤ D) (pn : 1 ≤ n)
    (case : (n ≤ n₀ ∧ w ≤ n^3) ∨ ∃ A : ℕ, n ≤ (2*A)^D ∧ A*w ≤ P*n^3) :
    w^D ≤ ((n₀+2)*max 1 P)^D*n^(3*D-1) := by
  have left : n₀ ≤ (n₀+2)*max 1 P :=
    (Nat.le_add_right n₀ 2).trans (Nat.le_mul_of_pos_right _ (by omega))
  have right : 2*P ≤ (n₀+2)*max 1 P := Nat.mul_le_mul (by omega) (le_max_right _ _)
  rcases case with ⟨bound,time⟩ | ⟨A,scale,time⟩
  · exact (power_small pd bound time).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left left D))
  · exact (power_large pd pn scale time).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left right D))

end Cerny192.Light

