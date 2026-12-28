/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Cycles191

/-!
# Filtered counts and readings of a pair of constant rows
-/

@[expose] public section

noncomputable section

namespace Cerny191.Two

open Finset Cerny104 Cerny105 Cerny110 Cerny123
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {C D F S T : Finset Q} {w u v p z : List A} {L n k : ℕ} {α β h e : ℝ}
    {f g : Q → ℝ}

theorem value_sum (δ : A → Q → Q) (f : Q → ℝ) (u : List A) (F : Finset Q) :
    value δ f u F = ∑ x ∈ univ.filter (fun x ↦ run δ u x ∈ F), f x := by
  rw [value,sum_filter]

theorem value_add (δ : A → Q → Q) (f g : Q → ℝ) (u : List A) (F : Finset Q) :
    value δ (f+g) u F = value δ f u F + value δ g u F := by
  simp only [value_sum,Pi.add_apply,sum_add_distrib]

theorem value_one (δ : A → Q → Q) (S : Finset Q) (α : ℝ) (u : List A) (F : Finset Q) :
    value δ (fun x ↦ if x ∈ S then α else 0) u F = α*(count δ S u F:ℝ) := by
  have eq : (univ.filter (fun x ↦ run δ u x ∈ F)).filter (fun x ↦ x ∈ S) =
      S.filter (fun x ↦ run δ u x ∈ F) := by
    ext x
    simp [and_comm]
  rw [value_sum,← sum_filter,eq,sum_const,nsmul_eq_mul,count,mul_comm]

theorem value_eq (δ : A → Q → Q) (C D : Finset Q) (α β : ℝ) (u : List A) (F : Finset Q) :
    value δ (row C D α β) u F = α*(count δ C u F:ℝ)+β*(count δ D u F:ℝ) := by
  exact (value_add δ (fun x ↦ if x ∈ C then α else 0)
    (fun x ↦ if x ∈ D then β else 0) u F).trans
      (congrArg₂ (· + ·) (value_one δ C α u F) (value_one δ D β u F))

omit [Fintype Q]

theorem count_sum (δ : A → Q → Q) (S : Finset Q) (u : List A) (F : Finset Q) :
    (count δ S u F:ℝ) = ∑ x ∈ S, if run δ u x ∈ F then (1:ℝ) else 0 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,count]

theorem count_bound (δ : A → Q → Q) (S : Finset Q) (u : List A) (F : Finset Q) :
    count δ S u F ≤ S.card := card_filter_le ..

theorem count_zero (δ : A → Q → Q) (S F : Finset Q) :
    count δ S [] F ≤ F.card := by
  apply card_le_card
  intro x hx
  exact (mem_filter.mp hx).2

#print axioms value_eq

end Cerny191.Two
