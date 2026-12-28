/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import Capacity
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Nat.Multiplicity

/-!
# Testing the last residue class of a prime power by a binomial coefficient

A single Vandermonde step suffices for the period.
-/

@[expose] public section

namespace ThreeRead

open Finset
open scoped Fin.CommRing Fin.NatCast

variable {p : ℕ} [NeZero p]

theorem period (hp : p.Prime) (e n : ℕ) :
    ((p^e + n).choose (p^e - 1) : Fin p) = (n.choose (p^e - 1) : Fin p) := by
  have h : 0 < p^e := Nat.pow_pos hp.pos
  rw [Nat.add_choose_eq, Nat.cast_sum]
  rw [sum_eq_single_of_mem (0, p^e - 1) (mem_antidiagonal.mpr (Nat.zero_add _))]
  · simp
  · rintro ⟨a,b⟩ hab hne
    have eab : a + b = p^e - 1 := mem_antidiagonal.mp hab
    have ha : a ≠ 0 := by
      intro eq
      exact hne (Prod.ext eq (by change b = _; omega))
    have hz : ((p^e).choose a : Fin p) = 0 :=
      Fin.natCast_eq_zero.mpr (hp.dvd_choose_pow ha (by omega))
    change ((↑((p^e).choose a * n.choose b)) : Fin p) = 0
    rw [Nat.cast_mul, hz, zero_mul]

theorem residue (hp : p.Prime) (e n : ℕ) :
    (n.choose (p^e - 1) : Fin p) = if p^e ∣ n + 1 then 1 else 0 := by
  have h : 0 < p^e := Nat.pow_pos hp.pos
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < p^e
    · by_cases hlast : n + 1 = p^e
      · have eq : p^e - 1 = n := by omega
        rw [eq, Nat.choose_self, Nat.cast_one, ite_eq_left (dvd_of_eq hlast.symm)]
      · have hlt : n < p^e - 1 := by omega
        have hd : ¬ p^e ∣ n + 1 := fun z ↦
          (show n + 1 < p^e by omega).not_ge (Nat.le_of_dvd (Nat.succ_pos _) z)
        rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, ite_eq_right hd]
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hn)
      rw [period hp, ih m (by omega), Nat.add_assoc]
      exact if_congr (Nat.dvd_add_iff_right (dvd_refl (p^e))) rfl rfl

theorem flip (hp : p.Prime) (e n : ℕ) :
    1 - (n.choose (p^e - 1) : Fin p) = if p^e ∣ n + 1 then 0 else 1 := by
  rw [residue hp e n]
  split <;> simp

end ThreeRead
