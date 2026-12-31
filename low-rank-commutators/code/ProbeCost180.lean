/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import ProbeMerge180

/-!
# From a nonzero projected reading to a genuine integer error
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

variable {J : Type*} [Fintype J] {μ : Law A} {y i : Q} {Z : List A → J → ℝ} {D : J → ℝ}

theorem occurrence_bound (δ : A → Q → Q) (P : Finset Q) (h : Prob μ) (v : List A)
    (y : Q) (hit : ∀ u : List A, Z u ⬝ᵥ D ≠ 0 →
      ∃ a ∈ S, act δ (u++a++v) (ones P) y ≠ 1) :
    occurrence μ Z D ≤ ∑ a ∈ S, misses δ P (post μ a) v y := by
  simp only [misses,post_eval]
  rw [← eval_sum μ S (fun a u ↦ bad (error δ (u++a++v) (ones P) y))]
  apply h.gen.mono
  intro u
  by_cases eq : Z u ⬝ᵥ D = 0
  · rw [bad,ite_eq_left eq]
    exact sum_nonneg fun _ _ ↦ (bad_range _).1
  obtain ⟨a,ha,k⟩ := hit u eq
  have one : bad (error δ (u++a++v) (ones P) y) = 1 :=
    ite_eq_right (sub_ne_zero.mpr k)
  exact ((bad_range _).2.trans one.ge).trans (single_le_sum
    (f:=fun r ↦ bad (error δ (u++r++v) (ones P) y)) (fun _ _ ↦ (bad_range _).1) ha)

theorem local_price (δ : A → Q → Q) (P : Finset Q) (h : Prob μ) (v : List A)
    (y i : Q) (count : S.card ≤ K)
    (high : held δ P μ i ≤ ((m:ℝ)+1) * occurrence μ Z D)
    (rep : ∃ u, Z u ⬝ᵥ D ≠ 0)
    (hit : ∀ u : List A, Z u ⬝ᵥ D ≠ 0 →
      ∃ a ∈ S, act δ (u++a++v) (ones P) y ≠ 1) :
    ∃ a ∈ S, held δ P μ i ≤ ((m+1:ℕ):ℝ)*K*misses δ P (post μ a) v y := by
  obtain ⟨u,ku⟩ := rep
  obtain ⟨a,ha,_⟩ := hit u ku
  let f := fun a ↦ misses δ P (post μ a) v y
  obtain ⟨b,mx,top⟩ := exists_max_image S f ⟨a,ha⟩
  have agg := sum_le_sum top
  rw [sum_const,nsmul_eq_mul] at agg
  have first := occurrence_bound δ P h v y hit
  have last : S.card*f b ≤ (K:ℝ)*f b :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) (misses_range δ P (h.post b) v y).1
  refine ⟨b,mx,?_⟩
  rw [Nat.cast_add,Nat.cast_one,mul_assoc]
  exact high.trans (mul_le_mul_of_nonneg_left (first.trans (agg.trans last)) (by positivity))

#print axioms local_price

end Cerny180.Thin
