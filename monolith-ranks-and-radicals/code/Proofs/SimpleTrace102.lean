/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.SimpleModule.IsAlgClosed
public import Mathlib.Tactic.LinearCombination

/-!
# Two tests for simple algebras over the complex numbers
-/

public section

noncomputable section

namespace Cerny102

open Matrix

/-- All cyclic linear forms on a matrix algebra are multiples of the usual trace. -/
theorem trace_single_factor {ι : Type*} [DecidableEq ι] [Fintype ι]
    (a : ι) (f : Matrix ι ι ℂ →ₗ[ℂ] ℂ) (cyc : ∀ x y, f (x * y) = f (y * x))
    (x : Matrix ι ι ℂ) :
    f x = x.trace * f (single a a 1) := by
  have one (i j : ι) (z : ℂ) : f (single i j z) = (single i j z).trace * f (single a a 1) := by
    have hf := cyc (single i a z) (single a j 1)
    by_cases h : j = i
    · subst j
      have sm : single a a z = z • (single a a (1 : ℂ)) := by
        ext u v
        simp [Matrix.single]
      simp only [single_mul_single_same, mul_one, one_mul] at hf
      rw [hf, sm, map_smul, smul_eq_mul, trace_single_eq_same]
    · rw [single_mul_single_same, mul_one, single_mul_single_of_ne (c := (1 : ℂ)) a j i h z,
        map_zero] at hf
      rw [hf, trace_single_eq_of_ne i j z (Ne.symm h), zero_mul]
  rw [matrix_eq_sum_single x]
  simp only [map_sum, trace_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ one i j _

/-- Cyclic functionals agree after cross-multiplying by their values at the identity. -/
theorem trace_proportional {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    [IsSimpleRing A] (f g : A →ₗ[ℂ] ℂ)
    (hf : ∀ x y, f (x * y) = f (y * x)) (hg : ∀ x y, g (x * y) = g (y * x)) (x : A) :
    f x * g 1 = f 1 * g x := by
  obtain ⟨n, hn, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed ℂ A
  have rep (l : A →ₗ[ℂ] ℂ) (hl : ∀ x y, l (x * y) = l (y * x)) (z : A) :
      l z = (e z).trace * l (e.symm (single 0 0 1)) := by
    have hh := trace_single_factor (0 : Fin n) (l.comp e.symm.toLinearMap)
      (fun x y ↦ by simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul]
                    exact hl _ _) (e z)
    simpa using hh
  rw [rep f hf x, rep g hg 1, rep f hf 1, rep g hg x]
  ring

/-- A linear test nonzero at one detects every nonzero two-sided ideal. -/
theorem sandwich_eq_zero {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    [IsSimpleRing A] (f : A →ₗ[ℂ] ℂ) (hf : f 1 ≠ 0) (d : A)
    (kill : ∀ x y, f (x * d * y) = 0) : d = 0 := by
  obtain ⟨n, hn, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed ℂ A
  apply e.injective
  rw [map_zero]
  ext i j
  change e d i j = 0
  by_contra h
  apply hf
  let l := f.comp e.symm.toLinearMap
  have he (k : Fin n) : l (single k k 1) = 0 := by
    have q := kill (e.symm (single k i (e d i j)⁻¹)) (e.symm (single j k 1))
    change f (e.symm (single k k 1)) = 0
    rw [← e.symm_apply_apply d, ← map_mul, ← map_mul, single_mul_mul_single,
      e.apply_symm_apply, inv_mul_cancel₀ h, mul_one] at q
    exact q
  have hu : l 1 = 0 := by
    rw [← sum_single_one, map_sum]
    exact Finset.sum_eq_zero fun k _ ↦ he k
  simpa [l] using hu

#print axioms trace_proportional
#print axioms sandwich_eq_zero

end Cerny102
