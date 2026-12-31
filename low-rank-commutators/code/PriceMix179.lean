/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import PriceDesign179

/-!
# Mixing the full pushed rows under a unit budget
-/

@[expose] public section

noncomputable section

namespace Cerny179

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny124 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet
open scoped Classical
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y : Q} {u v w z p : List A} {P : Finset Q} {S : Finset (List A)} {π : List A → ℝ}
    {a b c e k n s t x α β γ ρ ε τ L M B D T : ℝ} {f g : Q → ℝ}

namespace Priced

def blend (δ : A → Q → Q) (f : Q → ℝ) (S : Finset (List A))
    (π : List A → ℝ) (P : Finset Q) (s : ℝ) :=
  (weight S π s)⁻¹ •
    (f + (∑ u ∈ S, π u • act δ u f) + s • ones P)

theorem Plan.positive (h : Plan δ T f S π) (sl : 0 ≤ s) : 0 < weight S π s := by
  have := sum_nonneg h.nn
  unfold weight
  positivity

theorem Plan.mix_eq (h : Plan δ T f S π) (P : Finset Q) (sl : 0 ≤ s) :
    weight S π s • blend δ f S π P s =
      f + (∑ u ∈ S, π u • act δ u f) + s • ones P := by
  rw [blend,smul_smul,mul_inv_cancel₀ (h.positive sl).ne',one_smul]

theorem Plan.mix_nn (h : Plan δ T f S π) (P : Finset Q)
    (sl : 0 ≤ s) (pos : 0 ≤ f) :
    0 ≤ blend δ f S π P s := by
  exact smul_nonneg (inv_pos.mpr (h.positive sl)).le
    (add_nonneg (add_nonneg pos (sum_nonneg fun u hu ↦
      smul_nonneg (h.nn u hu) (act_nonneg δ u pos))) (smul_nonneg sl (ones_nonneg P)))

theorem Plan.mix_mass (h : Plan δ T f S π) (sl : 0 ≤ s) (mf : mass f = P.card) :
    mass (blend δ f S π P s) = P.card := by
  have eq : mass (∑ u ∈ S, π u • act δ u f) = (∑ u ∈ S, π u) * mass f := by
    unfold mass
    simp only [Finset.sum_apply]
    rw [sum_comm]
    change (∑ u ∈ S, mass (π u • act δ u f)) = _
    simp only [mass_smul,mass_act,← sum_mul]
    rfl
  apply mul_left_cancel₀ (h.positive sl).ne'
  rw [← mass_smul,h.mix_eq P sl,mass_add,mass_smul,mass_ones,mass_add,eq,mf,weight]
  ring

theorem Plan.mix_col (h : Plan δ T f S π) (P : Finset Q) (sl : 0 ≤ s)
    (w : List A) (y : Q) :
    weight S π s * error δ w (blend δ f S π P s) y = error δ w f y +
      (∑ u ∈ S, π u * error δ w (act δ u f) y) + s * error δ w (ones P) y := by
  have t := congrArg (fun g ↦ act δ w g y) (h.mix_eq P sl)
  simp only [map_add,map_smul,map_sum,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Finset.sum_apply,weight] at t
  simp only [weight,error,mul_sub (π _) _ 1,mul_one,sum_sub_distrib]
  linarith only [t]


theorem Plan.budget (h : Plan δ T f S π) (pay : Pays δ P p τ γ f L)
    (gp : 0 ≤ γ) (w : List A) :
    loss δ P τ f (w++p) +
        (∑ u ∈ S,π u*loss δ P τ (act δ u f) (w++p)) ≤
      (1+∑ u ∈ S,π u)*(L+4*γ*w.length)+4*γ := by
  have bound (u) : loss δ P τ (act δ u f) (w++p) ≤ L+4*γ*w.length + 4*γ*lengthCost u := by
    have t := pay (u++w)
    simp only [List.length_append,List.append_assoc,Nat.cast_add,loss,error,act_cat] at t
    simp only [loss,error,act_cat,lengthCost]
    linarith only [t,gp]
  have t := sum_le_sum (s := S) fun u hu ↦ mul_le_mul_of_nonneg_left (bound u) (h.nn u hu)
  simp only [mul_add (π _) (L+_),mul_left_comm (π _) (4*γ),sum_add_distrib,← sum_mul,
    ← mul_sum] at t
  linarith only [pay w,t,mul_le_of_le_one_right (show 0 ≤ 4*γ by positivity) h.cost]

#print axioms Plan.budget

end Priced

end Cerny179
