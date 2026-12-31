/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MarkPerspective179

/-!
# A perspective decreases under merging and clipping occupied markers
-/

@[expose] public section

noncomputable section

namespace Cerny179.Mark

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w p z : List A} {P : Finset Q} {f g : Q → ℝ} {S : Finset (List A)} {π : List A → ℝ}
    {c x d b r g₀ a k κ s B D E L M V γ ε τ ρ : ℝ} {j n l m H : ℕ}

variable {C D : Q → ℝ}

theorem push_line (δ : A → Q → Q) (u : List A) (τ : ℝ) (b f C : Q → ℝ) :
    ∑ y, line τ (b y) (act δ u f y) (act δ u C y) =
    ∑ x, line τ (b (run δ u x)) (f x) (C x) := by
  simp only [line,act_apply,mul_sum,← sum_sub_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single (run δ u x)]
  · simp
  · intro y _ ne
    simp [Ne.symm ne]
  · simp

theorem data_processing (δ : A → Q → Q) (u : List A) (tp : 0 < τ) (fl : 0 ≤ f)
    (z : ∀ x, f x = 0 → C x = 0) (dl : 0 ≤ D) (dc : D ≤ act δ u C)
    (zd : ∀ y, act δ u f y = 0 → D y = 0) :
    ∑ y, view τ (act δ u f y) (D y) ≤ ∑ x, view τ (f x) (C x) := by
  let b := fun y ↦ clipSlope τ (D y / act δ u f y)
  have sb (y : Q) : 0 ≤ b y ∧ b y ≤ 1 := ratio_slope tp (act_nonneg δ u fl y) (dl y)
  calc
    _ ≤ ∑ y, line τ (b y) (act δ u f y) (act δ u C y) := by
      apply sum_le_sum
      intro y _
      rw [view_line (zd y)]
      exact sub_le_sub (mul_le_mul_of_nonneg_left (dc y) (sb y).1) le_rfl
    _ = _ := push_line δ u τ b f C
    _ ≤ _ := sum_le_sum fun x _ ↦
      line_le tp (fl x) (z x) (sb (run δ u x)).1 (sb (run δ u x)).2

#print axioms data_processing

end Cerny179.Mark
