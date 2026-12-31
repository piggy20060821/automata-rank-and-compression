/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import SupportMix178

/-!
# Paying for every omitted multiplicity by the residual protection charge
-/

@[expose] public section

noncomputable section

namespace Cerny178.Physical

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny149 Cerny174.Events Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w p z : List A} {P : Finset Q} {f g : Q → ℝ} {S : Finset (List A)} {π : List A → ℝ}
    {c x d b r g₀ a k κ s B D E L M V γ ε τ ρ : ℝ} {j n l m H : ℕ}

omit [Fintype Q] [DecidableEq Q] in
theorem down_huber (tp : 0 < τ) (le : x ≤ r) :
    huber τ x ≤ huber τ r + (r-x) := by
  have h := rem_pos tp x r
  unfold rem at h
  linarith only [h,mul_le_mul_of_nonneg_right (slope_range τ x).1 (sub_nonneg.mpr le)]

omit [DecidableEq Q] in
theorem down_mass (le : g ≤ f) : mass g ≤ mass f :=
  sum_le_sum (fun y _ ↦ le y)

theorem down_loss (δ : A → Q → Q) (P : Finset Q) (w : List A) (tp : 0 < τ) (le : g ≤ f) :
    loss δ P τ g w ≤ loss δ P τ f w + (mass f-mass g) := by
  have cmp : act δ w g ≤ act δ w f := by
    have t := act_nonneg δ w (sub_nonneg.mpr le)
    rwa [map_sub,sub_nonneg] at t
  have one (y : Q) :
      huber τ (error δ w g y) ≤ huber τ (error δ w f y) +
        (act δ w f y - act δ w g y) := by
    have p := down_huber tp (show act δ w g y - 1 ≤ act δ w f y - 1 from by linarith only [cmp y])
    unfold error
    linarith only [p]
  have all := sum_le_sum (s:=P) fun y _ ↦ one y
  rw [sum_add_distrib] at all
  have more : ∑ y ∈ P, (act δ w f y-act δ w g y) ≤
      ∑ y, (act δ w f y-act δ w g y) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ ↦ sub_nonneg.mpr (cmp i))
  rw [sum_sub_distrib (s:=univ),← show mass (act δ w f) = ∑ y, act δ w f y from rfl,
      ← show mass (act δ w g) = ∑ y, act δ w g y from rfl,mass_act,mass_act] at more
  exact all.trans (add_le_add_right more _)

theorem balance (h : Menu δ ρ f S π) (sl : 0 ≤ s) (kl : 1 ≤ κ)
    (le : g ≤ mix δ ρ f S π P s)
    (t : weight S π s*r = (1+∑ u ∈ S,π u)*d+B) :
    weight S π s*(penalty P κ γ r g+(mass (mix δ ρ f S π P s)-mass g)) ≤
      (1+∑ u ∈ S,π u)*penalty P κ γ d f + (κ+1)*γ*B := by
  have plus := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right kl
    (sub_nonneg.mpr (down_mass le))) (h.positive sl).le
  have m := exact_mass h P sl
  unfold penalty
  unfold weight at t m plus ⊢
  linarith only [plus,congrArg (fun q : ℝ ↦ (κ+1)*γ*q) t,
    congrArg (fun q : ℝ ↦ κ*q) m]

#print axioms down_loss
#print axioms balance

end Cerny178.Physical
