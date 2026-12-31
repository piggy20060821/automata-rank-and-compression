/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MarkLarge179

/-!
# One design for all two-sided conditional tests at arbitrary columns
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

open Reading

variable {I : Type*} [Fintype I] {t : ℝ}

omit [DecidableEq Q] in
/-- The determinant design is selected before either the terminal or any tangent. -/
theorem marker_design (rows : I → Option Q → ℝ) :
    ∃ π : I → ℝ, 0 ≤ π ∧ (∑ i, π i) ≤ 1 ∧
      ∀ (col : Option Q → ℝ) (a b : I → Reading) (α β : I → ℝ) (t ε τ ρ r : ℝ),
      0 < ρ → 0 < τ → 0 ≤ r → 8 ≤ r*ρ*τ → 16*ε ≤ ρ*τ → t ≤ ε →
      (∀ i, (a i).Valid ρ ε) → (∀ i, (b i).Valid ρ ε) →
      (∀ i, 0 ≤ α i ∧ α i ≤ 1) → (∀ i, 0 ≤ β i ∧ β i ≤ 1) →
      (∀ i, col ⬝ᵥ rows i = (a i).signed - (b i).signed) →
      (∃ i, ρ/2 ≤ |(a i).signed - (b i).signed|) →
      ρ^3 ≤ 64*((Fintype.card Q:ℝ)+1)*τ *
        ∑ i, π i*((a i).fee τ (α i) (β i) r t + (b i).fee τ (α i) (β i) r t) := by
  obtain ⟨π,pq,tot,det⟩ := exact_design rows (by simp)
  refine ⟨π,pq,tot,?_⟩
  intro col a b α β t ε τ ρ r rp tp rl cap e tc ha hb lo hi form hit
  obtain ⟨i,h⟩ := hit
  have h₁ := pow_le_pow_left₀ (show 0 ≤ ρ/2 by positivity) h 2
  rw [sq_abs] at h₁
  have bound := det col i
  simp only [Fintype.card_option,Nat.cast_add,Nat.cast_one,form] at bound
  have each (j : I) := Reading.combined (ha j) (hb j) rp tp rl cap e tc (lo j) (hi j)
  have join := sum_le_sum (s:=univ) fun j _ ↦ mul_le_mul_of_nonneg_left (each j) (pq j)
  simp only [mul_left_comm (π _) ρ,mul_left_comm (π _) (8*τ),← mul_sum] at join
  have d : 0 ≤ (Fintype.card Q:ℝ)+1 := by positivity
  linarith only [mul_le_mul_of_nonneg_left (h₁.trans bound) rp.le,
    mul_le_mul_of_nonneg_left join d]

#print axioms marker_design

end Cerny179.Mark
