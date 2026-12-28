/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# A stationary probability row for a finite stochastic matrix
-/

@[expose] public section

noncomputable section

namespace Cerny192

open Finset
open scoped Classical

open Matrix

/-- A nonzero signed left eigenvector at one exists by the right kernel.
Its pointwise absolute value can only increase under transition. Since the total
mass is conserved, the absolute row is fixed, and normalizing yields a law. -/
theorem stationary_exists {I : Type*} [Fintype I] [Nonempty I]
    (T : I → I → ℝ) (nn : ∀ i j, 0 ≤ T i j) (rows : ∀ i, ∑ j, T i j = 1) :
    ∃ π : I → ℝ, 0 ≤ π ∧ (∑ i, π i) = 1 ∧ ∀ j, ∑ i, π i * T i j = π j := by
  let A : Matrix I I ℝ := Matrix.of T
  have row : A *ᵥ (1 : I → ℝ) = 1 := by
    ext i
    simpa only [A, mulVec, dotProduct, of_apply, Pi.one_apply, mul_one] using rows i
  have d : (A - 1).det = 0 := by
    refine exists_mulVec_eq_zero_iff.mp ⟨1, one_ne_zero, ?_⟩
    rw [sub_mulVec, row, one_mulVec, sub_self]
  obtain ⟨z, nz, hz⟩ := exists_vecMul_eq_zero_iff.mpr d
  rw [vecMul_sub, vecMul_one, sub_eq_zero] at hz
  have fixed (j : I) : ∑ i, z i * T i j = z j := congrFun hz j
  have below (j : I) (_ : j ∈ univ) : |z j| ≤ ∑ i, |z i| * T i j := by
    calc
      |z j| = |∑ i, z i * T i j| := congrArg abs (fixed j).symm
      _ ≤ ∑ i, |z i * T i j| := abs_sum_le_sum_abs _ _
      _ = ∑ i, |z i| * T i j := by
        exact sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_nonneg (nn i j)]
  have total : ∑ j, |z j| = ∑ j, ∑ i, |z i| * T i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ by rw [← mul_sum, rows, mul_one]
  have equal := (sum_eq_sum_iff_of_le below).mp total
  let m := ∑ i, |z i|
  have positive : 0 < m := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp nz
    exact sum_pos' (fun j _ ↦ abs_nonneg (z j)) ⟨i, mem_univ _, abs_pos.mpr hi⟩
  refine ⟨fun i ↦ |z i| / m, fun i ↦ div_nonneg (abs_nonneg _) positive.le, ?_, ?_⟩
  · simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ positive.ne'
  · intro j
    simp only [div_mul_eq_mul_div]
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← equal j (mem_univ _)]

end Cerny192
