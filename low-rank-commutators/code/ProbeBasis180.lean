/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Attack180

/-!
# Testing a linear family on at most its ambient dimension many inputs
-/

@[expose] public section

noncomputable section

namespace Cerny180.Thin

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet
open Cerny179.Mark
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w p z : List A} {P : Finset Q} {f g : Q → ℝ} {S : Finset (List A)} {π : List A → ℝ}
    {c x b r g₀ a κ s B D E M V γ ε τ ρ : ℝ} {j n l m H k d K L : ℕ}

variable {I J : Type*} [Fintype J]

/-- A single list detects every nonzero linear functional on the family.
The original index type can be infinite. -/
theorem sublist (v : I → J → ℝ) :
    ∃ S : Finset I, S.card ≤ Fintype.card J ∧
      ∀ g : J → ℝ, (∃ i, g ⬝ᵥ v i ≠ 0) → ∃ i ∈ S, g ⬝ᵥ v i ≠ 0 := by
  obtain ⟨K,a,_,sp,li⟩ := exists_linearIndependent' ℝ v
  let _ : Finite K := li.finite
  let _ : Fintype K := Fintype.ofFinite K
  have cap := li.fintype_card_le_finrank
  rw [Module.finrank_pi] at cap
  refine ⟨univ.image a,card_image_le.trans (by rwa [card_univ]),?_⟩
  intro g hit
  obtain ⟨i,ne⟩ := hit
  by_contra! fail
  have mem : v i ∈ Submodule.span ℝ (Set.range (v ∘ a)) := by
    rw [sp]
    exact Submodule.subset_span ⟨i,rfl⟩
  apply ne
  generalize v i = x at mem ⊢
  induction mem using Submodule.span_induction with
  | mem z m =>
    obtain ⟨j,rfl⟩ := m
    exact fail _ (mem_image_of_mem _ (mem_univ j))
  | zero => exact dotProduct_zero _
  | add x y _ _ l r => rw [dotProduct_add,l,r,add_zero]
  | smul a x _ h => rw [dotProduct_smul,h,smul_zero]

#print axioms sublist

end Cerny180.Thin
