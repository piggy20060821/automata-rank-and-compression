/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Simplex137
public import Common110

/-!
# Concatenating finite distributions on words
-/

@[expose] public section

noncomputable section

namespace Cerny149

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X S F : Finset Q} {x y z : Q} {u v w : List A}
    {n m k j t H L B J K : ℕ} {d b ε : ℝ} {f g h r : Q → ℝ}
    {I U : Type*} [Fintype I] [Fintype U] {p : I → ℝ} {q : U → ℝ}
    {W : I → List A} {V : U → List A}

def mean (δ : A → Q → Q) (p : I → ℝ) (W : I → List A) (f : Q → ℝ) (x : Q) :=
  avg p fun i ↦ act δ (W i) f x

theorem mean_sub (δ : A → Q → Q) (p : I → ℝ) (W : I → List A) (f g : Q → ℝ) :
    mean δ p W (f-g) = mean δ p W f - mean δ p W g := by
  funext x
  simp only [mean,map_sub,Pi.sub_apply,avg_sub]

theorem mean_smul (δ : A → Q → Q) (p : I → ℝ) (W : I → List A) (b : ℝ) (f : Q → ℝ) :
    mean δ p W (b • f) = b • mean δ p W f := by
  funext x
  simp only [mean,map_smul,Pi.smul_apply,smul_eq_mul,avg_mul]

theorem mean_mass (hp : Law p) (δ : A → Q → Q) (W : I → List A) (f : Q → ℝ) :
    mass (mean δ p W f) = mass f := by
  change ∑ x, avg p (fun i ↦ act δ (W i) f x) = _
  rw [← avg_sum (r:=fun i x ↦ act δ (W i) f x)]
  change avg p (fun i ↦ mass (act δ (W i) f)) = _
  simp only [mass_act,hp.constant]

theorem mean_bound (hp : Law p) (hf : 0 ≤ f) (i : I) (x : Q) :
    p i * act δ (W i) f x ≤ mean δ p W f x := by
  exact single_le_sum (f:=fun j ↦ p j * act δ (W j) f x)
    (fun j _ ↦ mul_nonneg (hp.1 j) (act_nonneg _ _ hf x)) (mem_univ i)

def product (p : I → ℝ) (q : U → ℝ) (i : I × U) := p i.1 * q i.2

theorem product_law (hp : Law p) (hq : Law q) : Law (product p q) := by
  refine ⟨fun i ↦ mul_nonneg (hp.1 i.1) (hq.1 i.2),?_⟩
  rw [Fintype.sum_prod_type]
  simp only [product,← mul_sum,hq.2,mul_one,hp.2]

theorem mean_sum (δ : A → Q → Q) (p : I → ℝ) (W : I → List A) (f : Q → ℝ) :
    mean δ p W f = ∑ i, p i • act δ (W i) f := by
  funext x
  simp only [mean,avg,sum_apply,Pi.smul_apply,smul_eq_mul]

theorem mean_concat (δ : A → Q → Q) (p : I → ℝ) (W : I → List A) (q : U → ℝ)
    (V : U → List A) (f : Q → ℝ) :
    mean δ (product p q) (fun ij ↦ W ij.1 ++ V ij.2) f =
      mean δ q V (mean δ p W f) := by
  rw [mean_sum,mean_sum,mean_sum,Fintype.sum_prod_type]
  simp only [map_sum,map_smul,Finset.smul_sum,product,act_cat,smul_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [mul_comm]

#print axioms mean_concat

end Cerny149
