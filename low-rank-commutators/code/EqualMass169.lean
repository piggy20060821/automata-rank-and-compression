/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import TwoLoss169

/-!
# Coupled transport of two rows of equal mass
-/

@[expose] public section

noncomputable section

namespace Cerny169

open Finset Cerny104 Cerny105
open scoped Classical

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E R : Finset Q} {x y z : Q} {u v w p : List A}
    {n m k h d H L B J K D T N M j s i c e g a t l r q U : ℕ}
open Cerny110 Cerny123 Cerny137 Cerny149
variable {f b f' b' : Q → ℝ} {γ ε ρ : ℝ}
    {I Z : Type*} [Fintype I] [Fintype Z] {π : I → ℝ} {σ : Z → ℝ}
    {W : I → List A} {V : Z → List A}
open Cerny155.Redirect Cerny156.Redirect Cerny156.Variable
open Cerny167
variable {z₀ : List A} {μ : ℝ}
variable {G P Df Nf g₁ g₂ : Q → ℝ} {η θ ξ ψ : ℝ}

def Gap (f G : Q → ℝ) (ε : ℝ) : Prop :=
  ∃ P N : Q → ℝ, 0 ≤ P ∧ 0 ≤ N ∧ mass P = mass N ∧ mass P ≤ ε ∧ f-G = P-N

omit [DecidableEq Q] in
theorem Gap.mass_eq (z : Gap f G ε) : mass f = mass G := by
  obtain ⟨P,D,_,_,m,_,eq⟩ := z
  have a := congrArg mass eq
  rw [mass_sub,mass_sub,m] at a
  linarith

omit [DecidableEq Q] in
theorem Gap.budget (z : Gap f G ε) : 0 ≤ ε := by
  obtain ⟨_,_,p,_,_,b₀,_⟩ := z
  exact (nonneg_mass p).trans b₀

omit [DecidableEq Q] in
theorem Gap.test (z : Gap f G ε) (S : Finset Q) :
    (∑ x ∈ S, G x) ≤ (∑ x ∈ S, f x) + ε := by
  obtain ⟨P,D,hp,hd,m,b₀,eq⟩ := z
  have u : ∑ x ∈ S, G x ≤ ∑ x ∈ S, (f x + D x) := by
    apply sum_le_sum
    intro x _
    have y := congrFun eq x
    simp only [Pi.sub_apply] at y
    linarith only [y,show 0 ≤ P x from hp x]
  rw [sum_add_distrib] at u
  exact u.trans (add_le_add_right ((sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun x _ _ ↦ hd x)).trans (m.ge.trans b₀)) _)

theorem Gap.move (z : Gap f G ε) (δ : A → Q → Q) (w : List A) :
    Gap (act δ w f) (act δ w G) ε := by
  obtain ⟨P,D,hp,hd,m,b₀,eq⟩ := z
  exact ⟨_,_,act_nonneg δ w hp,act_nonneg δ w hd,by simpa [mass_act],
    by simpa only [mass_act] using b₀,by rw [← map_sub,eq,map_sub]⟩

omit [DecidableEq Q] in
theorem Gap.resize (z : Gap f G ε) (rf : f' ≤ f) (rg : g₁ ≤ G) (eq : mass f' = mass g₁) :
    Gap f' g₁ (ε+(mass f-mass f')) := by
  have u := z.mass_eq
  obtain ⟨P,D,hp,hd,m,b₀,w⟩ := z
  refine ⟨P+(G-g₁),D+(f-f'),add_nonneg hp (sub_nonneg.mpr rg),
    add_nonneg hd (sub_nonneg.mpr rf),?_,?_,?_⟩
  · rw [mass_add,mass_add,mass_sub,mass_sub,u,m,eq]
  · rw [mass_add,mass_sub,u,eq]
    exact add_le_add_left b₀ _
  · rw [show P = f-G+D from (sub_eq_iff_eq_add.mp w.symm)]
    abel

#print axioms Gap.resize

end Cerny169
