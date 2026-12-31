/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Topology.Instances.Matrix
public import Price124
public import Mathlib.Algebra.Order.Ring.Pow

/-!
# A finite set of weighted rows controlling every linear observation
-/

@[expose] public section

noncomputable section

namespace Cerny176.Design

open Finset Matrix
open scoped Classical

variable {I Q : Type*} [Fintype I] [Fintype Q] [DecidableEq Q]
    {v : I → Q → ℝ} {p : I → ℝ} {η a t : ℝ} {Z : Matrix Q Q ℝ}

/-- The unused part of a subprobability pays for an isotropic comparison. -/
def blend (η : ℝ) (v : I → Q → ℝ) (p : I → ℝ) : Matrix Q Q ℝ :=
  ((1 - ∑ i, p i) * η) • 1 + ∑ i, p i • vecMulVec (v i) (v i)

theorem blend_zero (η : ℝ) (v : I → Q → ℝ) :
    (blend η v 0).det = η ^ Fintype.card Q := by
  simp [blend]

theorem blend_continuous (η : ℝ) (v : I → Q → ℝ) :
    Continuous (fun p ↦ (blend η v p).det) := by
  apply Continuous.matrix_det
  unfold blend
  fun_prop

theorem optimum (η : ℝ) (v : I → Q → ℝ) (pos : 0 < η) :
    ∃ p : I → ℝ, 0 ≤ p ∧ (∑ i, p i) ≤ 1 ∧ 0 < (blend η v p).det ∧
      ∀ q : I → ℝ, 0 ≤ q → (∑ i, q i) ≤ 1 → (blend η v q).det ≤ (blend η v p).det := by
  let X := {q : I → ℝ | 0 ≤ q} ∩ {q | ∑ i, q i ≤ (1 : ℝ)}
  have co : IsCompact X := by
    refine (isCompact_Icc (a := (0 : I → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
    · exact (isClosed_Ici).inter (isClosed_le (by fun_prop) continuous_const)
    intro q h
    exact ⟨h.1, fun i ↦ (single_le_sum (fun j _ ↦ h.1 j) (mem_univ i)).trans h.2⟩
  have z : (0 : I → ℝ) ∈ X := ⟨by simp, by simp⟩
  obtain ⟨p, hp, best⟩ := co.exists_isMaxOn ⟨0, z⟩ (blend_continuous η v).continuousOn
  have lo : (blend η v 0).det ≤ (blend η v p).det := best z
  rw [blend_zero] at lo
  exact ⟨p, hp.1, hp.2, lt_of_lt_of_le (by positivity) lo, fun _ l r ↦ best ⟨l, r⟩⟩

omit [Fintype Q] in
theorem update (v : I → Q → ℝ) (η : ℝ) (hp : 0 ≤ p) (hs : (∑ i, p i) ≤ 1)
    (a0 : 0 ≤ a) (a1 : a ≤ 1) (i : I) :
    ∃ q : I → ℝ, 0 ≤ q ∧ (∑ j, q j) ≤ 1 ∧
      blend η v q = a • blend η v p + (1 - a) • vecMulVec (v i) (v i) := by
  let q : I → ℝ := fun j ↦ a * p j + if j = i then 1 - a else 0
  have total : ∑ j, q j = a * (∑ j, p j) + (1 - a) := by
    simp [q, sum_add_distrib, mul_sum]
  refine ⟨q, fun j ↦ add_nonneg (mul_nonneg a0 (hp j)) ?_, ?_, ?_⟩
  · split
    · exact sub_nonneg.mpr a1
    exact le_rfl
  · rw [total]
    linarith [mul_le_mul_of_nonneg_left hs a0]
  unfold blend
  rw [total, show (1 - (a * (∑ j, p j) + (1 - a))) * η =
      a * ((1 - (∑ j, p j)) * η) by ring, mul_smul, smul_add]
  simp only [q, add_smul, mul_smul, ite_smul, zero_smul, sum_add_distrib,
    ← smul_sum, sum_ite_eq', mem_univ, ite_true, add_assoc]

theorem determinant_change (hZ : 0 < Z.det) (b : Q → ℝ) (t : ℝ) :
    (Z + t • vecMulVec b b).det = Z.det * (1 + t * (b ⬝ᵥ (Z⁻¹ *ᵥ b))) := by
  have inv : Z *ᵥ (Z⁻¹ *ᵥ b) = b := by
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hZ.ne'), one_mulVec]
  have key : Z + t • vecMulVec b b = Z * (1 + vecMulVec (t • (Z⁻¹ *ᵥ b)) b) := by
    rw [mul_add, mul_one, Matrix.mul_vecMulVec, mulVec_smul, inv, smul_vecMulVec]
  have eq (u : Q → ℝ) : vecMulVec u b = replicateCol Unit u * replicateRow Unit b := by
    ext x y
    simp [Matrix.mul_apply, vecMulVec]
  rw [key, det_mul, eq, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul,
    smul_eq_mul]

theorem leverage (n : 0 < Fintype.card Q) (hZ : 0 < Z.det) (b : Q → ℝ)
    (best : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        (s • Z + (1 - s) • vecMulVec b b).det ≤ Z.det) :
    b ⬝ᵥ (Z⁻¹ *ᵥ b) ≤ 2 * (Fintype.card Q : ℝ) := by
  let N : ℝ := Fintype.card Q
  have np : 1 ≤ N := by unfold N; exact_mod_cast n
  let t : ℝ := (2 * N)⁻¹
  have eq : 2 * N * t = 1 := mul_inv_cancel₀ (by linarith)
  have tp : 0 < t := inv_pos.mpr (by linarith)
  have tl : t ≤ 1 / 2 := by linarith [mul_le_mul_of_nonneg_right np tp.le]
  let a := 1 - t
  have ap : 0 < a := by unfold a; linarith
  have al : a ≤ 1 := sub_le_self _ tp.le
  have lb : 1 / 2 ≤ a ^ Fintype.card Q := by
    have z := one_add_mul_le_pow (a := -t) (by linarith) (Fintype.card Q)
    change 1 + N * -t ≤ (1 + -t) ^ Fintype.card Q at z
    rw [← sub_eq_add_neg] at z
    unfold a
    linarith
  have u := best a ap.le al
  have h : a • Z + (1 - a) • vecMulVec b b =
      a • (Z + (t/a) • vecMulVec b b) := by
    rw [smul_add, smul_smul, mul_div_cancel₀ _ ap.ne', show 1 - a = t by unfold a; ring]
  rw [h, det_smul, determinant_change hZ] at u
  have bnd : a ^ Fintype.card Q * (1 + t/a * (b ⬝ᵥ (Z⁻¹ *ᵥ b))) ≤ 1 := by
    apply le_of_mul_le_mul_left _ hZ
    linarith
  have q : 1 + t/a * (b ⬝ᵥ (Z⁻¹ *ᵥ b)) ≤ 2 := by
    apply le_of_mul_le_mul_left _ (pow_pos ap (Fintype.card Q))
    linarith
  have e : t * (b ⬝ᵥ (Z⁻¹ *ᵥ b)) ≤ a := by
    rw [div_mul_eq_mul_div] at q
    exact (div_le_one ap).mp (by linarith)
  apply le_of_mul_le_mul_left _ tp
  change t * _ ≤ t * (2 * N)
  linarith

end Cerny176.Design
