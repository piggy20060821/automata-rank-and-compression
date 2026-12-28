/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Mixing149

/-!
# Nonnegative bills paid by genuine short words
-/

@[expose] public section

noncomputable section

namespace Cerny184

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149
open scoped Classical

namespace Shade
universe uQ uA uI
variable {Q : Type uQ} {A : Type uA} {I : Type uI}
    [Fintype Q] [DecidableEq Q] [Fintype I] {δ : A → Q → Q}
    {f g h G w : Q → ℝ} {p : I → ℝ} {W : I → List A}
    {u v : List A} {L T k j : ℕ} {d b c B : ℝ}

def Bill (δ : A → Q → Q) (f : Q → ℝ) (L : ℕ) (b : ℝ) (g : Q → ℝ) : Prop :=
  ∃ (I : Type uQ) (_ : Fintype I) (p : I → ℝ) (W : I → List A),
    0 ≤ p ∧ (∑ i, p i) ≤ b ∧ (∀ i, (W i).length ≤ L) ∧ g = mean δ p W f

theorem Bill.zero (δ : A → Q → Q) (f : Q → ℝ) (L : ℕ) : Bill δ f L 0 0 := by
  refine ⟨Q, inferInstance, 0, fun _ ↦ [], le_rfl, by simp, fun _ ↦ by simp, ?_⟩
  ext x
  simp [mean, avg]

theorem Bill.add (hg : Bill δ f L b g) (hh : Bill δ f L c h) :
    Bill δ f L (b+c) (g+h) := by
  obtain ⟨J, _, p₁, W₁, a₁, m₁, t₁, rfl⟩ := hg
  obtain ⟨K, _, p₂, W₂, a₂, m₂, t₂, rfl⟩ := hh
  refine ⟨J ⊕ K, inferInstance, Sum.elim p₁ p₂, Sum.elim W₁ W₂, ?_, ?_, ?_, ?_⟩
  · rintro (x | y)
    · exact a₁ x
    · exact a₂ y
  · simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using!
      add_le_add m₁ m₂
  · rintro (x | y)
    · exact t₁ x
    · exact t₂ y
  · ext x
    simp [mean, avg, Fintype.sum_sum_type]

theorem Bill.relax (hg : Bill δ f L b g) (tl : L ≤ T) (bc : b ≤ c) :
    Bill δ f T c g := by
  obtain ⟨J, _, q, V, a, m, t, rfl⟩ := hg
  exact ⟨J, inferInstance, q, V, a, m.trans bc, fun i ↦ (t i).trans tl, rfl⟩

theorem Bill.nonneg (hg : Bill δ f L b g) (hf : 0 ≤ f) : 0 ≤ g := by
  obtain ⟨J, _, q, V, a, _, _, rfl⟩ := hg
  intro x
  exact sum_nonneg fun i _ ↦ mul_nonneg (a i) (act_nonneg δ (V i) hf x)

theorem shift_mean (δ : A → Q → Q) (v : List A) (p : I → ℝ) (W : I → List A)
    (f : Q → ℝ) : act δ v (mean δ p W f) = mean δ p (fun i ↦ W i ++ v) f := by
  have eq : mean δ p W f = ∑ i, p i • (act δ (W i) f) := by
    ext x
    simp [mean, avg, sum_apply]
  rw [eq, map_sum]
  ext x
  simp [mean, avg, sum_apply, act_cat]

theorem Bill.shift (hg : Bill δ f L b g) (v : List A) :
    Bill δ f (L+v.length) b (act δ v g) := by
  obtain ⟨J, _, q, V, a, m, t, rfl⟩ := hg
  refine ⟨J, inferInstance, q, fun i ↦ V i ++ v, a, m, ?_, shift_mean δ v q V f⟩
  intro i
  rw [List.length_append]
  exact Nat.add_le_add_right (t i) _

theorem Bill.scale (hg : Bill δ f L b g) (hc : 0 ≤ c) :
    Bill δ f L (c*b) (c • g) := by
  obtain ⟨J, _, q, V, a, m, t, rfl⟩ := hg
  refine ⟨J, inferInstance, fun i ↦ c*q i, V, fun i ↦ mul_nonneg hc (a i), ?_, t, ?_⟩
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left m hc
  · ext x
    simp [mean, avg, mul_sum, mul_assoc]

end Shade

end Cerny184
