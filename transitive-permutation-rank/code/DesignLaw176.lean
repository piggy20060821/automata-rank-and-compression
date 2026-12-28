/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MatrixDesign176
public import Mathlib.Topology.Sequences
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Simultaneous second-moment control over every test vector
-/

@[expose] public section

noncomputable section

namespace Cerny176.Design

open Finset Matrix
open scoped Classical

variable {I Q : Type*} [Fintype I] [Fintype Q] [DecidableEq Q]
    {v : I → Q → ℝ} {p : I → ℝ} {η a t : ℝ} {Z : Matrix Q Q ℝ}

theorem form (η : ℝ) (v : I → Q → ℝ) (p : I → ℝ) (x y : Q → ℝ) :
    x ⬝ᵥ (blend η v p *ᵥ y) =
      ((1 - ∑ i, p i) * η) * (x ⬝ᵥ y) + ∑ i, p i * ((x ⬝ᵥ v i) * (y ⬝ᵥ v i)) := by
  have one (u : Q → ℝ) : vecMulVec u u *ᵥ y = (y ⬝ᵥ u) • u := by
    rw [vecMulVec_mulVec, dotProduct_comm y]
    ext j
    exact mul_comm _ _
  simp only [blend, add_mulVec, smul_mulVec, sum_mulVec, one_mulVec, one, dotProduct_add,
    dotProduct_smul, dotProduct_sum, smul_eq_mul]
  congr 1
  exact sum_congr rfl fun i _ ↦ by ring

theorem semidefinite (v : I → Q → ℝ) (hη : 0 < η) (hp : 0 ≤ p)
    (hs : (∑ i, p i) ≤ 1) (x : Q → ℝ) : 0 ≤ x ⬝ᵥ (blend η v p *ᵥ x) := by
  rw [form]
  have q : 0 ≤ x ⬝ᵥ x := sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  exact add_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hs) hη.le) q)
    (sum_nonneg fun i _ ↦ mul_nonneg (hp i) (mul_self_nonneg _))

omit [DecidableEq Q] in
theorem cauchy (psd : ∀ x : Q → ℝ, 0 ≤ x ⬝ᵥ (Z *ᵥ x))
    (symm : ∀ x y : Q → ℝ, x ⬝ᵥ (Z *ᵥ y) = y ⬝ᵥ (Z *ᵥ x))
    (x y : Q → ℝ) (ht : 0 < t) (hy : y ⬝ᵥ (Z *ᵥ y) ≤ t) :
    (x ⬝ᵥ (Z *ᵥ y)) ^ 2 ≤ t * (x ⬝ᵥ (Z *ᵥ x)) := by
  let a := x ⬝ᵥ (Z *ᵥ y)
  have s := psd (t • x - a • y)
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct, smul_dotProduct, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at s
  rw [symm y x] at s
  apply le_of_mul_le_mul_left _ ht
  unfold a at s
  linarith [mul_le_mul_of_nonneg_left hy (sq_nonneg (x ⬝ᵥ (Z *ᵥ y)))]

/-- Uniform leverage. No full-rank hypothesis on the candidate rows is needed. -/
theorem design (v : I → Q → ℝ) (ne : 0 < Fintype.card Q) (hη : 0 < η) :
    ∃ p : I → ℝ, 0 ≤ p ∧ (∑ i, p i) ≤ 1 ∧ ∀ (x : Q → ℝ) (i : I),
      (x ⬝ᵥ v i)^2 ≤ 2 * (Fintype.card Q : ℝ) *
        (η * (x ⬝ᵥ x) + ∑ j, p j * (x ⬝ᵥ v j)^2) := by
  obtain ⟨p, hp, hs, hd, best⟩ := optimum η v hη
  refine ⟨p, hp, hs, fun x i ↦ ?_⟩
  let Z := blend η v p
  have le : v i ⬝ᵥ (Z⁻¹ *ᵥ v i) ≤ 2 * (Fintype.card Q : ℝ) := by
    apply leverage ne hd
    intro s h0 h1
    obtain ⟨q, hq, qs, eq⟩ := update v η hp hs h0 h1 i
    rw [← eq]
    exact best q hq qs
  let y := Z⁻¹ *ᵥ v i
  have zy : Z *ᵥ y = v i := by
    unfold y
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd.ne'), one_mulVec]
  have bound : y ⬝ᵥ (Z *ᵥ y) ≤ 2 * (Fintype.card Q : ℝ) := by
    rw [zy, dotProduct_comm]
    exact le
  have eq (a b : Q → ℝ) : a ⬝ᵥ (Z *ᵥ b) = b ⬝ᵥ (Z *ᵥ a) := by
    unfold Z
    rw [form, form, dotProduct_comm a b]
    congr 1
    exact sum_congr rfl fun j _ ↦ by ring
  have nn : 0 < 2 * (Fintype.card Q : ℝ) := by positivity
  have res := cauchy (semidefinite v hη hp hs) eq x y nn bound
  change (x ⬝ᵥ (Z *ᵥ y)) ^ 2 ≤ 2 * (Fintype.card Q : ℝ) * (x ⬝ᵥ (Z *ᵥ x)) at res
  rw [zy] at res
  refine res.trans (mul_le_mul_of_nonneg_left ?_ nn.le)
  unfold Z
  rw [form]
  simp only [sq]
  apply add_le_add_left
  have q : 0 ≤ x ⬝ᵥ x := sum_nonneg fun j _ ↦ mul_self_nonneg (x j)
  apply mul_le_mul_of_nonneg_right _ q
  have tot := sum_nonneg (s := univ) (fun j _ ↦ hp j)
  linarith [mul_nonneg tot hη.le]


open Filter Topology

omit [DecidableEq Q] in
/-- Removing the auxiliary isotropic comparison by compactness. -/
theorem exact_design (v : I → Q → ℝ) (ne : 0 < Fintype.card Q) :
    ∃ p : I → ℝ, 0 ≤ p ∧ (∑ i, p i) ≤ 1 ∧ ∀ (x : Q → ℝ) (i : I),
      (x ⬝ᵥ v i)^2 ≤ 2 * (Fintype.card Q : ℝ) * ∑ j, p j * (x ⬝ᵥ v j)^2 := by
  classical
  let e := fun m : ℕ ↦ 1 / ((m : ℝ) + 1)
  have ep (m : ℕ) : 0 < e m := by unfold e; positivity
  choose σ hp hs hb using fun m ↦ design v ne (ep m)
  have box (m : ℕ) : σ m ∈ Set.Icc (0 : I → ℝ) 1 :=
    ⟨hp m, fun i ↦ (single_le_sum (fun j _ ↦ hp m j) (mem_univ i)).trans (hs m)⟩
  obtain ⟨p, inside, φ, mono, lim⟩ := isCompact_Icc.tendsto_subseq box
  have each := tendsto_pi_nhds.mp lim
  refine ⟨p, inside.1, le_of_tendsto (tendsto_finsetSum univ fun i _ ↦ each i)
    (Eventually.of_forall fun m ↦ hs (φ m)), fun x i ↦ ?_⟩
  have el : Tendsto (e ∘ φ) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp mono.tendsto_atTop
  have a : Tendsto (fun m ↦ ∑ j, σ (φ m) j * (x ⬝ᵥ v j)^2) atTop
      (𝓝 (∑ j, p j * (x ⬝ᵥ v j)^2)) :=
    tendsto_finsetSum univ fun j _ ↦ (each j).mul_const _
  have l := ((el.mul_const (x ⬝ᵥ x)).add a).const_mul (2 * (Fintype.card Q : ℝ))
  have b := ge_of_tendsto l (Eventually.of_forall fun m ↦ hb (φ m) x i)
  simpa using b

#print axioms exact_design

end Cerny176.Design
