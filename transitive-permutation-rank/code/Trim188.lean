/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Keeper188

/-!
# One simultaneous selection across all bits and all prefix kernels
-/

@[expose] public section

noncomputable section

namespace Cerny188.Charts

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny174 Cerny174.Events
open scoped Classical

variable {Q A I J : Type*} [Fintype Q] [DecidableEq Q] [Fintype I] [Fintype J]
    {δ : A → Q → Q} {P X Y S U R : Finset Q} {u v w z r p : List A}
    {L B e K M : ℕ} {ρ γ η ε θ D : ℝ} {π : I → ℝ} {W : I → List A}


variable {φ : Q → ℕ} {x y : Q} {σ : Q → Fin K → Bool}

/-- Distinct labels in one fibre must have opposite signs in every coordinate. -/
def legal (δ : A → Q → Q) (σ : Q → Fin K → Bool) (R : Finset Q) (w : List A) : Prop :=
  ∀ x ∈ R, ∀ y ∈ R, x ≠ y → run δ w x = run δ w y → ∀ h, σ x h ≠ σ y h

def trim (δ : A → Q → Q) (R : Finset Q) (σ : Q → Fin K → Bool) (φ : Q → ℕ)
    (w : List A) :=
  R.filter (fun x ↦ ∀ y ∈ R, run δ w y = run δ w x → ∀ i, σ y i = σ x i → φ x ≤ φ y)

theorem trim_sub (δ : A → Q → Q) (R : Finset Q) (σ : Q → Fin K → Bool)
    (φ : Q → ℕ) (w : List A) : trim δ R σ φ w ⊆ R := filter_subset ..

theorem trim_legal (δ : A → Q → Q) (R : Finset Q) (σ : Q → Fin K → Bool)
    (h : Function.Injective φ) (w : List A) : legal δ σ (trim δ R σ φ w) w := by
  intro x hx y hy ne eq i e
  obtain ⟨a,b⟩ := mem_filter.mp hx
  obtain ⟨c,d⟩ := mem_filter.mp hy
  exact ne (h (le_antisymm (b y c eq.symm i e.symm) (d x a eq i e)))

theorem trim_mono (σ : Q → Fin K → Bool) (φ : Q → ℕ)
    (ker : ∀ x ∈ R, ∀ y ∈ R, run δ u x = run δ u y → run δ w x = run δ w y) :
    trim δ R σ φ w ⊆ trim δ R σ φ u := by
  intro x hx
  obtain ⟨a,b⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨a,fun y hy e ↦ b y hy (ker y hy x a e)⟩

theorem trim_prefix (δ : A → Q → Q) (R : Finset Q) (σ : Q → Fin K → Bool)
    (φ : Q → ℕ) (u v : List A) : trim δ R σ φ (u++v) ⊆ trim δ R σ φ u :=
  trim_mono _ _ (fun _ _ _ _ e ↦ by simp only [run_cat,Function.comp_apply,e])

theorem trim_covers (δ : A → Q → Q) (R : Finset Q) (σ : Q → Fin K → Bool)
    (φ : Q → ℕ) (w : List A) : go δ (trim δ R σ φ w) w = go δ R w := by
  refine Finset.Subset.antisymm (go_mono δ (trim_sub ..) w) ?_
  have sub : keepers δ R φ w ⊆ trim δ R σ φ w := by
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨a,fun y hy e _ _ ↦ b y hy e⟩
  exact (keepers_onto δ R φ w) ▸ go_mono δ sub w

theorem trim_marked (sub : Y ⊆ R) (ok : legal δ σ Y w)
    (first : ∀ x ∈ Y, ∀ y, y ∉ Y → φ x < φ y) :
    Y ⊆ trim δ R σ φ w := by
  intro x hx
  refine mem_filter.mpr ⟨sub hx,fun y _ eq i e ↦ ?_⟩
  by_cases hy : y ∈ Y
  · by_cases h : y = x
    · exact h ▸ le_rfl
    exact (ok y hy x hx h eq i e).elim
  exact (first x hx y hy).le

#print axioms trim_legal
#print axioms trim_covers
#print axioms trim_marked

end Cerny188.Charts
