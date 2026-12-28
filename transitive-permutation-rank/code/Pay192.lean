/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Gap192

/-!
# A finite budget for stationary tests at the selected scale
-/

@[expose] public section

noncomputable section

namespace Cerny192.Light

open Finset

variable {I : Type*} [Fintype I] {q t A B n : ℕ}


/-- The bit length forces the base to exceed the cubic coefficient needed by
the stationary tail estimate. -/
theorem base_large (hq : 1 ≤ q) (ha : 2 ≤ A) (base : 16*q*(t+1) ≤ A)
    (height : A^((8*q)^(q+1)) ≤ n) (bits : 2*q^2*n ≤ 2^t) : 4*q^3 ≤ A := by
  have sq : q^2 ≤ (8*q)^(q+1) :=
    (Nat.pow_le_pow_left (by omega : q ≤ 8*q) 2).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have tlarge : q^2 ≤ t := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc
      _ ≤ A^(q^2) := Nat.pow_le_pow_left ha _
      _ ≤ _ := (Nat.pow_le_pow_right (by omega) sq).trans height
      _ ≤ 2*q^2*n := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ _ := bits
  calc
    4*q^3 = 4*q*q^2 := by ring
    _ ≤ 16*q*(t+1) := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ _ := base

/-- The quotient rounded upward is affordable even after all list entries
and all possible doubling steps have been paid. -/
theorem cost (hq : 1 ≤ q) (ha : 2 ≤ A) (ab : A ≤ B) (base : 16*q*(t+1) ≤ A)
    (scale : B^(7*q) ≤ n) :
    A*(((B^3+1)^q+1)*((q+1)*(2*t+2))*((n/B^(7*q)+1)*t)) ≤ n := by
  have pb : 0 < B := by omega
  have mb : (n/B^(7*q)+1)*B^(7*q) ≤ 2*n := by
    rw [add_mul, one_mul, two_mul]
    exact add_le_add (Nat.div_mul_le_self _ _) scale
  have hb : B^3+1 ≤ B^4 := by
    rw [pow_succ]
    exact Nat.succ_le_of_lt (lt_mul_of_one_lt_right (by positivity) (by omega))
  have list : (B^3+1)^q+1 ≤ 2*B^(4*q) := by
    rw [pow_mul, two_mul]
    exact add_le_add (Nat.pow_le_pow_left hb q) (by change 0 < (B^4)^q; positivity)
  have tA : t ≤ A := by
    have h := Nat.le_mul_of_pos_left (t+1) (by positivity : 0 < 16*q)
    omega
  have LA : 4*((q+1)*(2*t+2)) ≤ A := by
    refine le_trans ?_ base
    calc
      _ ≤ 4*((2*q)*(2*t+2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = _ := by ring
  have c : 4*A*((q+1)*(2*t+2))*t ≤ B^(3*q) := by
    calc
      _ = A*(4*((q+1)*(2*t+2)))*t := by ring
      _ ≤ A*A*A := Nat.mul_le_mul (Nat.mul_le_mul_left A LA) tA
      _ = A^3 := by ring
      _ ≤ B^3 := Nat.pow_le_pow_left ab _
      _ ≤ _ := Nat.pow_le_pow_right pb (by omega)
  apply le_of_mul_le_mul_right _ (show 0 < B^(7*q) by positivity)
  calc
    _ = A*((B^3+1)^q+1)*((q+1)*(2*t+2))*((n/B^(7*q)+1)*B^(7*q))*t := by ring
    _ ≤ A*(2*B^(4*q))*((q+1)*(2*t+2))*(2*n)*t :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ list)) mb)
    _ = 4*A*((q+1)*(2*t+2))*t*(n*B^(4*q)) := by ring
    _ ≤ B^(3*q)*(n*B^(4*q)) := Nat.mul_le_mul_right _ c
    _ = _ := by rw [show 7*q = 3*q + 4*q by omega, pow_add]; ring


/-- Choose the heavy set, list cutoff K, and step length M*t. The final inequality
already includes a full list, all logarithmic doubling factors, and the base A. -/
theorem pay [DecidableEq I] (π : I → ℝ) (law : 0 ≤ π) (total : ∑ i, π i = 1)
    (size : Fintype.card I ≤ q) (hq : 1 ≤ q) (ht : 1 ≤ t) (base : 16*q*(t+1) ≤ A)
    (height : A^((8*q)^(q+1)) ≤ n) (bits : 2*q^2*n ≤ 2^t) :
    ∃ (B M K : ℕ) (H : Finset I), 1 ≤ M ∧ 0 < B ∧
      (∀ i ∈ H, 1 ≤ (B:ℝ)*π i) ∧
      (∑ i ∈ Hᶜ, π i ≤ (M:ℝ)*(1/(2*(q:ℝ)^2*n))*∑ i ∈ H, π i) ∧
      1 ≤ (2:ℝ)^t*(1/(2*(q:ℝ)^2*n)) ∧ 2*q*(B+1)*A ≤ K ∧
      (q+1)*(2*t+2) ≤ n ∧ A*(((K+1)^q+1)*((q+1)*(2*t+2))*(M*t)) ≤ n := by
  have hA : 16*q ≤ A :=
    (Nat.le_mul_of_pos_right _ (show 0 < t+1 by omega)).trans base
  have ha : 2 ≤ A := by omega
  have big := base_large hq ha base height bits
  obtain ⟨j,hj,split⟩ := gap π (by exact_mod_cast ha : (2:ℝ) ≤ A) hq size
  let B := A^((8*q)^j)
  have ab : A ≤ B := Nat.le_self_pow (by positivity) A
  have pb : 0 < B := by omega
  have bign : B^(8*q) ≤ n := by
    dsimp only [B]
    rw [← pow_mul, ← pow_succ]
    exact (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega)
      (Nat.succ_le_succ hj))).trans height
  have scale : B^(7*q) ≤ n := (Nat.pow_le_pow_right pb (by omega)).trans bign
  have bn : B ≤ n := (Nat.le_self_pow (show 7*q ≠ 0 by omega) B).trans scale
  have pn : 0 < n := by omega
  let M := n/B^(7*q)+1
  have mtime : n ≤ M*B^(7*q) := by
    rw [mul_comm]
    exact (Nat.lt_mul_div_succ n (show 0 < B^(7*q) by positivity)).le
  have sep (i) : 1 ≤ (B:ℝ)*π i ∨ π i * (B:ℝ)^(8*q) ≤ 1 := by
    simpa only [B, Nat.cast_pow] using split i
  obtain ⟨H,high,mass⟩ := partition π law total size hq
    (show (0:ℝ) < n by exact_mod_cast pn)
    (show 4*(q:ℝ)^3 ≤ B by exact_mod_cast (big.trans ab))
    (show (n:ℝ) ≤ M*(B:ℝ)^(7*q) by exact_mod_cast mtime) sep
  refine ⟨B,M,B^3,H,Nat.succ_pos _,pb,high,mass,?_,?_,?_,cost hq ha ab base scale⟩
  · rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast bits
  · calc
      2*q*(B+1)*A ≤ 2*q*(2*B)*A := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = 4*q*B*A := by ring
      _ ≤ B*B*B := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) ab
      _ = B^3 := by ring
  · calc
      _ ≤ (2*q)*(2*t+2) := Nat.mul_le_mul_right _ (by omega)
      _ = 4*q*(t+1) := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ (show 4*q ≤ 16*q by omega)).trans
        (base.trans (ab.trans bn))

end Cerny192.Light

