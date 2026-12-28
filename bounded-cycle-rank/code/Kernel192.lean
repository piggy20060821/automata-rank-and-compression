/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Orbits192

/-!
# The induced finite chain on the cycles and its uniform entry bound
-/

@[expose] public section

noncomputable section

namespace Cerny192

open Finset
open scoped Classical

open Cerny104 Cerny105 Cerny110 Cerny123 Cerny191.Two Cerny192.Game

namespace Many

universe uQ uA uI uJ
variable {Q : Type uQ} {A : Type uA} {I : Type uI} {J : Type uJ}
    {δ : A → Q → Q} {a : List A} {b q : ℕ} {R : I → Finset Q}

namespace Front

variable [Fintype Q] [Fintype J] {P : Orbits δ a R}

/-- Average over starting points of a cycle, then over the chosen words. -/
def kernel (D : Front P q J) (i k : I) : ℝ :=
  ∑ j, (D.p j * ((R i).card : ℝ)⁻¹) *
    ∑ x ∈ R i, if P.land (run δ (D.u j) x) = k then (1 : ℝ) else 0

theorem col_card (P : Orbits δ a R) (i : I) : 0 < ((R i).card : ℝ) := by
  exact_mod_cast card_pos.mpr (P.live i)

theorem count_nonneg (D : Front P q J) (i k : I) (j : J) :
    0 ≤ ∑ x ∈ R i, if P.land (run δ (D.u j) x) = k then (1 : ℝ) else 0 := by
  exact sum_nonneg fun x _ ↦ by split <;> norm_num

theorem kernel_floor (D : Front P q J) (i k : I) :
    1 / (2 * (q : ℝ) ^ 2 * Fintype.card Q) ≤ D.kernel i k := by
  obtain ⟨j, pj, x, hx, visit⟩ := D.paths i k
  have ci := col_card P i
  have cn : ((R i).card : ℝ) ≤ Fintype.card Q := by exact_mod_cast card_le_univ (R i)
  have one : 1 ≤ ∑ y ∈ R i, if P.land (run δ (D.u j) y) = k then (1 : ℝ) else 0 := by
    have h := single_le_sum (s := R i)
      (f := fun y ↦ if P.land (run δ (D.u j) y) = k then (1 : ℝ) else 0)
      (fun y _ ↦ by split <;> norm_num) hx
    simpa only [visit, ite_true] using h
  have cost (z : J) : 0 ≤ D.p z * ((R i).card : ℝ)⁻¹ :=
    mul_nonneg (D.positive z).le (inv_nonneg.mpr ci.le)
  refine le_trans ?_ (single_le_sum
    (fun z _ ↦ mul_nonneg (cost z) (D.count_nonneg i k z)) (mem_univ j))
  refine le_trans ?_ (le_mul_of_one_le_right (cost j) one)
  rw [div_mul_eq_div_div, div_eq_mul_inv _ (Fintype.card Q : ℝ)]
  exact mul_le_mul pj (one_div_le_one_div_of_le ci cn |> fun h ↦ by simpa using h)
    (by positivity) (D.positive j).le

variable [Fintype I]

theorem kernel_read (D : Front P q J) (i : I) (f : I → ℝ) :
    ∑ k, D.kernel i k * f k =
      ∑ j, (D.p j * ((R i).card : ℝ)⁻¹) * ∑ x ∈ R i, f (P.land (run δ (D.u j) x)) := by
  unfold kernel
  simp only [sum_mul, mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← mul_sum, ← mul_sum]
  rw [sum_comm]
  simp

theorem kernel_total (D : Front P q J) (i : I) : ∑ k, D.kernel i k = 1 := by
  have h := D.kernel_read i (fun _ ↦ 1)
  simpa only [mul_one, sum_const, nsmul_eq_mul, mul_assoc,
    inv_mul_cancel₀ (col_card P i).ne', D.total] using h

end Front

end Many

end Cerny192
