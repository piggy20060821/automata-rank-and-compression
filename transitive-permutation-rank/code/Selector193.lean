/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Marginal150
public import RankFromTest192

/-!
# One family of short tests, selected once for all columns
-/

@[expose] public section

noncomputable section

namespace Cerny193

open Finset Cerny104 Cerny105 Cerny110 Cerny123
open scoped Classical

namespace Activity

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {C D F S T : Finset Q} {w u v p z : List A} {L n k : ℕ} {α β h e : ℝ}
    {a : List A} {f : Q → ℝ} {b q K l m t : ℕ} {ρ σ ε : ℝ}

open Cerny192.Game Cerny191.Two Cerny149 Cerny150
variable {I J : Type*} [Fintype I] [Fintype J]

open Module

theorem select_rows (δ : A → Q → Q) (f : Q → ℝ) :
    ∃ D : Finset (List A), D.card ≤ Fintype.card Q ∧
      (∀ b ∈ D, b.length ≤ Fintype.card Q) ∧
      ∀ U : Submodule ℝ (Q → ℝ), (∀ b ∈ D, act δ b f ∈ U) →
        ∀ w, act δ w f ∈ U := by
  let X : Set (Q → ℝ) := {g | ∃ b : List A, b.length ≤ Fintype.card Q ∧ act δ b f = g}
  obtain ⟨v,pick,sp,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ X
  change ∀ i, ∃ b : List A, b.length ≤ Fintype.card Q ∧ act δ b f = v i at pick
  choose B cost eq using pick
  refine ⟨univ.image B,card_image_le.trans ?_,?_,?_⟩
  · rw [card_univ,Fintype.card_fin]
    exact (Submodule.finrank_le _).trans (finrank_pi ℝ).le
  · intro b hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    exact cost i
  intro U onD w
  have sub : Submodule.span ℝ X ≤ U := by
    rw [← sp]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [← eq]
    exact onD _ (mem_image_of_mem _ (mem_univ i))
  have inc : rows δ {f} (Fintype.card Q) ≤ Submodule.span ℝ X := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,hg,u,hu,rfl⟩
    have e : g = f := hg
    subst g
    exact Submodule.subset_span (show act δ u f ∈ X from ⟨u,hu,rfl⟩)
  exact sub (inc (rows_all (Nat.le_add_left _ _) (Set.mem_singleton f) w))

#print axioms select_rows

end Activity

end Cerny193
