/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Corrected179

/-!
# Converting a real focus into an exact common system of packing inequalities
-/

@[expose] public section

noncomputable section

namespace Cerny179.Priced

open Finset
open scoped Classical

open Cerny104 Cerny105 Cerny110 Cerny123 Cerny124

open Cerny177 Cerny177.Waves
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y z i j : Q} {b : A} {u v w t p : List A} {B : Finset Q}
    {x β r e : ℝ} {f g : Q → ℝ} {K L H M n h : ℕ} {T ε : ℝ} {P : Finset ℕ}

open Function

variable {D : Q → ℝ} {S U V : Finset Q} {m d : ℕ} {F : (Q → ℝ) → Prop}

variable {Λ Y : Finset ℝ} {ρ η X C : ℝ} {g' : Q → ℝ}

def palette (Λ : Finset ℝ) : Finset ℝ := {-1,0,1} ∪ Λ ∪ Λ.image (fun x ↦ -x)

structure Packed (δ : A → Q → Q) (S : Finset Q) (i : Q) (H : ℕ) (g' : Q → ℝ) : Prop where
  nn : 0 ≤ g'
  supp : ∀ j ∉ S, g' j = 0
  mark : g' i = 1
  low : ∀ u : List A, u.length ≤ H → ∀ j, act δ u g' j ≤ 1

theorem Focus.low_restricted (a : Focus δ w g i H X η)
    (S : Finset Q) (lu : u.length ≤ H) (z : Q) :
    (∑ j ∈ S, g j * (if run δ u j = z then 1 else 0)) ≤ X+η := by
  apply le_trans _ (a.low _ lu z)
  rw [act_apply]
  simp only [mul_ite,mul_one,mul_zero]
  apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
  intro j _ _
  split
  · exact a.nn j
  exact le_rfl

omit [Fintype Q] [DecidableEq Q] in
theorem rescale (S : Finset Q) (g D : Q → ℝ) (X : ℝ) :
    (∑ z ∈ S, g z/X * D z) = (∑ z ∈ S, g z * D z)/X := by
  simp only [Finset.sum_div,div_mul_eq_mul_div]

theorem Focus.packed (a : Focus δ w g i H X η) (mark : i ∈ S)
    (h : Corrected (palette Λ) ρ S (fun z ↦ g z/X) g')
    (px : 0 < X) (pr : 0 < ρ) (pay : η ≤ ρ*X) :
    Packed δ S i H g' := by
  have lo (w : List A) (lw : w.length ≤ H) (z : Q) : act δ w g' z ≤ 1 := by
    let D (j : Q) : ℝ := if run δ w j = z then 1 else 0
    have mem (j : Q) (_ : j ∈ S) : D j ∈ palette Λ := by
      unfold D
      split <;> simp [palette]
    have cost : (∑ j ∈ S, g j / X * D j) ≤ 1+ρ := by
      rw [rescale,div_le_iff₀ px]
      apply (a.low_restricted S lw z).trans
      linarith only [pay]
    have q := h.transfer D mem 1 (by simp [palette]) cost
    rw [act_apply]
    simpa only [reading,D,mul_ite,mul_one,mul_zero] using q
  refine ⟨h.nn,h.supp,le_antisymm (by simpa using lo [] (by simp) i) ?_,lo⟩
  let D (j : Q) : ℝ := if j = i then -1 else 0
  have mem (j : Q) (_ : j ∈ S) : D j ∈ palette Λ := by
    unfold D
    split <;> simp [palette]
  have cost : (∑ j ∈ S, g j / X * D j) ≤ -1+ρ := by
    simp only [D,mul_ite,mul_neg_one,mul_zero,sum_ite_eq',ite_eq_left mark]
    have u : 1 ≤ g i/X := (one_le_div px).mpr a.high
    linarith only [pr,u]
  have q := h.transfer D mem (-1) (by simp [palette]) cost
  simpa [D,reading] using q

theorem Focus.correct (a : Focus δ w g i H X η) (mark : i ∈ S)
    (prec : Precise S.card (palette Λ) ρ)
    (px : 0 < X) (pr : 0 < ρ) (small : ρ ≤ 1) (pay : η ≤ ρ*X) :
    ∃ g', Packed δ S i H g' ∧ Corrected (palette Λ) ρ S (fun z ↦ g z/X) g' := by
  have nn : 0 ≤ (fun z ↦ g z/X) := fun z ↦ div_nonneg (a.nn z) px.le
  have low (z : Q) : g z/X ≤ 2 := by
    rw [div_le_iff₀ px]
    have u : g z ≤ X+η := by simpa using a.low [] (by simp) z
    linarith only [pay,u,mul_le_mul_of_nonneg_right small px.le]
  obtain ⟨h,ok⟩ := prec.correct nn low
  exact ⟨h,a.packed mark ok px pr pay,ok⟩

#print axioms Focus.correct

end Cerny179.Priced
