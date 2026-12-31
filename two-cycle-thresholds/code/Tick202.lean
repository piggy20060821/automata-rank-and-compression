/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Exit104
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.Ring.Fin
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

/-!
# Counting the cost of moving a pointer and gaining occupied columns
-/

@[expose] public section

noncomputable section

namespace Cerny202.Copies

open Finset
open scoped Classical

namespace Counter

variable {m C E k a d s t D L : ℕ}

/-- A gain in the number of occupied columns cannot also use the free swap.
The relation of the old and new phase then charges an entire extra turn. -/
theorem gain (hm : 1 ≤ m) (he : E < m) (h : C + k + a ≡ E [MOD m])
    (small : a ≤ d) (paid : (m-1)*d < C+k) (pos : 0 < d)
    (new : 0 < a → E = 0) :
    E + m*(a+1) ≤ C + k + a := by
  have md : E + m*(a+1) ≡ E [MOD m] := by
    rw [add_comm]
    exact Nat.ModEq.modulus_mul_add
  apply (md.trans h.symm).le_of_lt_add
  rw [Nat.mul_add, Nat.mul_one]
  have one : (m-1)*a + a = m*a := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hm]
  rcases Nat.eq_or_lt_of_le small with eq|lt
  · rw [← eq] at pos paid
    have := new pos
    omega
  · have b := Nat.mul_le_mul_left (m-1) lt
    rw [Nat.mul_succ] at b
    omega

/-- Without a gain the pointer can still move, including a swap at zero cost. -/
theorem stay (hm : 1 ≤ m) (he : E ≤ m) (h : C + k + a ≡ E [MOD m])
    (small : (m-1)*a ≤ k) (new : 0 < a → E = 0)
    (idle : k = 0 → E = C) :
    E + m*a ≤ C + k + a := by
  by_cases h0 : a = 0
  · subst a
    simp only [Nat.mul_zero, add_zero] at h ⊢
    by_cases hk : k = 0
    · rw [idle hk]; omega
    apply h.symm.le_of_lt_add
    omega
  have one : (m-1)*a + a = m*a := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hm]
  rw [new (by omega)]
  omega

/-- A local inequality for a general clocked finite transformation action. -/
theorem step (hm : 1 ≤ m) (he : E ≤ m) (h : C + k + a ≡ E [MOD m])
    (small : a ≤ d) (gap : (m-1)*d ≤ k) (new : 0 < a → E = 0)
    (idle : k = 0 → E = C) (count : t ≤ s+1)
    (growth : s < t → E < m ∧ (m-1)*d < C+k ∧ 0 < d) :
    (m-1)*(D+a) + m*t + E ≤ (m-1)*D + m*s + C + k := by
  rw [Nat.mul_add]
  have one : (m-1)*a + a = m*a := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hm]
  by_cases inc : s < t
  · obtain ⟨h₁,h₂,h₃⟩ := growth inc
    have b := gain hm h₁ h small h₂ h₃ new
    rw [Nat.mul_succ] at b
    rw [show t = s + 1 by omega, Nat.mul_succ]
    omega
  have b := stay hm he h ((Nat.mul_le_mul_left _ small).trans gap) new idle
  have r := Nat.mul_le_mul_left m (Nat.le_of_not_gt inc)
  omega

#print axioms step
end Counter

end Cerny202.Copies
