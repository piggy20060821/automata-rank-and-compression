/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MarkPackets179

/-!
# The first-moment detector, with true action dependence of either row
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

variable {μ η : Law A} {σ : ℝ} {f : Q → ℝ}
    {rows : List A → Q → ℝ} {y : Q} {q : S → ℝ} {B : List A → ℝ}

structure ScalarPlan (δ : A → Q → Q) (S : Finset (List A))
    (f : Q → ℝ) (rows : List A → Q → ℝ) (q : S → ℝ) : Prop where
  nn : 0 ≤ q
  tot : ∑ i, q i ≤ 1
  det : ∀ (v : List A) (y : Q) (i : S),
    (error δ v (rows i.val) y - error δ v f y)^2 ≤
      2*(Fintype.card Q:ℝ)*∑ j : S, q j*(error δ v (rows j.val) y - error δ v f y)^2

theorem scalar_plan (δ : A → Q → Q) (S : Finset (List A))
    (f : Q → ℝ) (rows : List A → Q → ℝ) (ne : 0 < Fintype.card Q) :
    ∃ q, ScalarPlan δ S f rows q := by
  obtain ⟨q,nn,tot,det⟩ := exact_design (fun i : S ↦ rows i.val - f) ne
  refine ⟨q,nn,tot,?_⟩
  intro v y i
  let X := fun x ↦ if run δ v x = y then (1:ℝ) else 0
  have each (j : S) : X ⬝ᵥ (rows j.val - f) = error δ v (rows j.val) y - error δ v f y := by
    rw [error,error,sub_sub_sub_cancel_right,act_apply,act_apply,← sum_sub_distrib]
    unfold dotProduct
    apply sum_congr rfl
    intro z _
    simp only [X,Pi.sub_apply]
    split <;> simp
  simpa only [each] using det X i

theorem ScalarPlan.screen (h : ScalarPlan δ S f rows q) (sp : 0 < σ) (ep : 0 < ε)
    (small : ε ≤ σ) (cap : 8*σ*k ≤ ε^2)
    (center : |x| ≤ σ/2) (base : |error δ v f y| ≤ ε)
    (one : (Fintype.card Q:ℝ) * rem σ x (error δ v f y) ≤ b)
    (many : ∀ u, (Fintype.card Q:ℝ) * rem σ x (error δ v (rows u) y) ≤ B u)
    (cheap : b + batch q (fun i : S ↦ i.val) B < k) :
    ∀ u ∈ S, |error δ v (rows u) y| ≤ 2*ε := by
  intro u hu
  by_contra! large
  have far : ε ≤ |error δ v (rows u) y-error δ v f y| := by
    linarith only [large,base,abs_sub_abs_le_abs_sub (error δ v (rows u) y) (error δ v f y)]
  have low := control (R:=univ) (q:=q) (zeta:=fun i : S ↦ error δ v (rows i.val) y)
    sp center (Nat.cast_nonneg (Fintype.card Q)) ep small (fun i _ ↦ h.nn i) h.tot
    (fun i _ ↦ h.det v y i) ⟨⟨u,hu⟩,mem_univ _,far⟩
  have joint := sum_le_sum (s:=univ) fun i _ ↦ mul_le_mul_of_nonneg_left (many i.val) (h.nn i)
  simp only [mul_left_comm (q _) (Fintype.card Q:ℝ),← mul_sum] at joint
  rw [batch_val] at cheap
  linarith only [cap,low,mul_le_mul_of_nonneg_left one sp.le,
    mul_le_mul_of_nonneg_left joint sp.le,mul_lt_mul_of_pos_left cheap sp]

#print axioms ScalarPlan.screen

end Cerny179.Mark
