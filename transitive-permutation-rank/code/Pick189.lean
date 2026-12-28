/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Search189

/-!
# Charging new physical columns by their rank increase
-/

@[expose] public section

noncomputable section

namespace Cerny189.Follow

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny174 Cerny174.Events
open scoped Classical
open Cerny188.Charts Module

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq A]
    {δ : A → Q → Q} {R : Finset Q} {t u v w z : List A}
    {L U : Finset (List A)} {n B e h k K : ℕ} {θ : ℝ} {σ : Q → Fin K → Bool}


variable {I : Type*} [DecidableEq I] {E J : Finset I}

def generated (g : I → Q → ℝ) (E : Finset I) : Submodule ℝ (Q → ℝ) :=
  Submodule.span ℝ (g '' (E : Set I))

omit [Fintype Q] [DecidableEq Q] [DecidableEq I] in
theorem included (g : I → Q → ℝ) {i : I} (hi : i ∈ E) : g i ∈ generated g E :=
  Submodule.subset_span ⟨i,hi,rfl⟩

omit [Fintype Q] [DecidableEq Q] [DecidableEq I] in
theorem generated_mono (g : I → Q → ℝ) (h : E ⊆ J) : generated g E ≤ generated g J :=
  Submodule.span_mono (Set.image_mono (coe_subset.mpr h))

omit [DecidableEq Q] in
theorem pick (g : I → Q → ℝ)
    (size : finrank ℝ (generated g (E ∪ J)) ≤ finrank ℝ (generated g E) + e) :
    ∃ T ⊆ J, T.card ≤ e ∧ ∀ i ∈ J, g i ∈ generated g (E ∪ T) := by
  induction e generalizing E with
  | zero =>
    rw [Nat.add_zero] at size
    have eq := Submodule.eq_of_le_of_finrank_le (generated_mono g subset_union_left) size
    refine ⟨∅,empty_subset _,Nat.zero_le _,?_⟩
    rw [union_empty,eq]
    exact fun _ hi ↦ included _ (mem_union_right _ hi)
  | succ e ih =>
    by_cases done : ∀ i ∈ J, g i ∈ generated g E
    · exact ⟨∅,empty_subset _,Nat.zero_le _,by rwa [union_empty]⟩
    push Not at done
    obtain ⟨i,hi,absent⟩ := done
    have lt : generated g E < generated g (insert i E) := by
      refine lt_of_le_not_ge (generated_mono _ (subset_insert ..)) ?_
      exact fun le ↦ absent (le (included g (mem_insert_self ..)))
    have step := Submodule.finrank_lt_finrank_of_lt lt
    have size' : finrank ℝ (generated g (insert i E ∪ J)) ≤
        finrank ℝ (generated g (insert i E)) + e := by
      have eq : insert i E ∪ J = E ∪ J := by ext; simp; grind
      rw [eq]
      omega
    obtain ⟨T,sub,card,span⟩ := ih size'
    refine ⟨insert i T,insert_subset hi sub,(card_insert_le ..).trans
      (Nat.succ_le_succ card),?_⟩
    have eq : E ∪ insert i T = insert i E ∪ T := by ext; simp
    rwa [eq]

/-- Test indexed by the history before the common ending z and by its output value. -/
def col (δ : A → Q → Q) (z : List A) (j : List A × Q) (x : Q) : ℝ :=
  if run δ (j.1 ++ z) x = j.2 then 1 else 0

def width (δ : A → Q → Q) (z : List A) (L : Finset (List A)) :=
  finrank ℝ (generated (col δ z) (L ×ˢ univ))

omit [DecidableEq A] in
theorem width_le (δ : A → Q → Q) (z : List A) (L : Finset (List A)) :
    width δ z L ≤ Fintype.card Q := by
  unfold width
  rw [← finrank_pi ℝ]
  exact Submodule.finrank_le _

end Cerny189.Follow
