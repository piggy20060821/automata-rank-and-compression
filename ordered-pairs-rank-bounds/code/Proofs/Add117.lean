/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Linear117
public import Arcs115

/-!
# Accounting for new vertices in a union of two actual images
-/

@[expose] public section

noncomputable section

namespace Cerny117

open Finset Cerny104 Cerny105 Cerny110 Cerny114 Cerny115

variable {Q A : Type*} [DecidableEq Q] {δ : A → Q → Q}
    {X Y Z U V W S T : Finset Q} {x y z : Q} {u v w : List A}
    {n m r t i j k h l d e b s L B D : ℕ}

variable [Fintype Q] {T' E : ℕ → Finset Q} {J : Finset ℕ}

omit [Fintype Q] in
theorem arcs_mono {P : Finset Q} (a : U ⊆ V) (b : S ⊆ P) (E : ℕ → Finset Q) (J : Finset ℕ) :
    arcs E J U S ≤ arcs E J V P := by
  unfold arcs
  apply le_trans _ (sum_le_sum_of_subset a)
  apply sum_le_sum
  intro x _
  apply card_le_card
  intro y my
  obtain ⟨m,p⟩ := mem_partners.mp my
  exact mem_partners.mpr ⟨b m,p⟩

omit [Fintype Q] in
theorem arcs_union (E : ℕ → Finset Q) (J : Finset ℕ) (U V W : Finset Q) :
    arcs E J U (V ∪ W) ≤ arcs E J U V + arcs E J U W := by
  unfold arcs
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro y my
  obtain ⟨m,p⟩ := mem_partners.mp my
  rcases mem_union.mp m with a|a
  · exact mem_union_left _ (mem_partners.mpr ⟨a,p⟩)
  exact mem_union_right _ (mem_partners.mpr ⟨a,p⟩)

omit [Fintype Q] in
theorem arcs_full (E : ℕ → Finset Q) (J : Finset ℕ) (U V : Finset Q) :
    arcs E J U V ≤ U.card * V.card :=
  arcs_bound E J U V fun _ ↦ card_le_card (fun _ m ↦ (mem_partners.mp m).1)

omit [Fintype Q] in
theorem arcs_add (E : ℕ → Finset Q) (J : Finset ℕ) (U V : Finset Q) :
    arcs E J (U ∪ V) (U ∪ V) ≤ arcs E J U U + arcs E J V V + 2*arcs E J V U := by
  have n := arcs_union E J (U ∪ V) U V
  rw [arcs_symm E J (U ∪ V) U,arcs_symm E J (U ∪ V) V] at n
  have a := arcs_union E J U U V
  have b := arcs_union E J V U V
  rw [arcs_symm E J U V] at a
  omega

omit [Fintype Q] in
theorem arcs_two (E : ℕ → Finset Q) (J : Finset ℕ) (U V : Finset Q) :
    arcs E J (U ∪ V) (U ∪ V) ≤ arcs E J U U + arcs E J V V +
      2*((V \ U).card*(U \ V).card) := by
  have f : U ∪ (V \ U) = U ∪ V := by ext; simp
  have g : U ∪ V = V ∪ (U \ V) := by ext; simp; tauto
  have inc : U ⊆ U ∪ V := subset_union_left
  have acc : V \ U ⊆ V := sdiff_subset
  have h : arcs E J (U ∪ V) (U ∪ V) =
      arcs E J U (U ∪ V) + arcs E J (V \ U) (U ∪ V) := by
    have eq : (U ∪ V) \ U = V \ U := by ext; simp; tauto
    unfold arcs
    rw [← sum_sdiff inc,eq,add_comm]
  have w : arcs E J U (U ∪ V) ≤ arcs E J U U + arcs E J (V \ U) U := by
    have m := arcs_union E J U U (V\U)
    rwa [f,arcs_symm E J U (V\U)] at m
  have z : arcs E J (V \ U) (U ∪ V) ≤ arcs E J (V \ U) V + arcs E J (V \ U) (U \ V) := by
    rw [g]
    exact arcs_union ..
  have a : arcs E J (V \ U) U + arcs E J (V \ U) V ≤
      arcs E J V V + arcs E J (V \ U) (U \ V) := by
    have eq : V \ (V \ U) = V ∩ U := by ext; simp
    have same : arcs E J V V = arcs E J (V ∩ U) V + arcs E J (V \ U) V := by
      unfold arcs
      conv_lhs => rw [← sum_sdiff acc,eq]
    have de : U = (V ∩ U) ∪ (U \ V) := by ext; simp; tauto
    have q := arcs_union E J (V \ U) (V ∩ U) (U \ V)
    rw [← de,arcs_symm E J (V \ U) (V ∩ U)] at q
    have r := arcs_mono (Subset.refl (V ∩ U)) acc E J
    omega
  have cap := arcs_full E J (V \ U) (U \ V)
  omega

end Cerny117
