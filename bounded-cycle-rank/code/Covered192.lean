/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import ReachRows192

/-!
# One observable tight throughout a convex family
-/

@[expose] public section

noncomputable section

namespace Cerny192

open Finset Cerny104 Cerny105 Cerny110 Cerny123
open scoped Classical

namespace Game

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {C D F S T : Finset Q} {w u v p z : List A} {L n k : ℕ} {α β h e : ℝ}
    {a : List A} {f : Q → ℝ} {b J K l m : ℕ} {q ρ σ ε : ℝ}

/-- A finite union of proper coordinate faces cannot cover a midpoint-convex
family unless one coordinate is tight on the entire family. -/
theorem covered {E I : Type*} [AddCommGroup E] [Module ℝ E]
    (R : Set E) (live : R.Nonempty)
    (mid : ∀ x ∈ R, ∀ y ∈ R, (2:ℝ)⁻¹ • (x+y) ∈ R)
    (U : Finset I) (obs : I → E →ₗ[ℝ] ℝ)
    (ub : ∀ x ∈ R, ∀ i ∈ U, obs i x ≤ h)
    (cover : ∀ x ∈ R, ∃ i ∈ U, h ≤ obs i x) :
    ∃ i ∈ U, ∀ x ∈ R, obs i x = h := by
  by_contra! neg
  have drop (i) (hi : i ∈ U) : ∃ x ∈ R, obs i x < h := by
    obtain ⟨x,hx,no⟩ := neg i hi
    exact ⟨x,hx,lt_of_le_of_ne (ub x hx i hi) no⟩
  have joint (V : Finset I) (sub : V ⊆ U) : ∃ x ∈ R, ∀ i ∈ V, obs i x < h := by
    induction V using Finset.induction_on with
    | empty =>
      obtain ⟨x,hx⟩ := live
      exact ⟨x,hx,by simp⟩
    | @insert i V _ ih =>
      obtain ⟨hi,small⟩ := insert_subset_iff.mp sub
      obtain ⟨x,hx,dx⟩ := ih small
      obtain ⟨y,hy,dy⟩ := drop i hi
      refine ⟨_,mid x hx y hy,?_⟩
      intro j hj
      rw [map_smul,map_add,smul_eq_mul]
      rcases mem_insert.mp hj with rfl|hV
      · linarith only [ub x hx j hi,dy]
      · linarith only [dx j hV,ub y hy j (small hV)]
  obtain ⟨x,hx,low⟩ := joint U (Subset.refl _)
  obtain ⟨i,hi,g⟩ := cover x hx
  exact not_lt.mpr g (low i hi)

#print axioms covered

end Game

end Cerny192
