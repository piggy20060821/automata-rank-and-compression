/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import DepthControl180

/-!
# An exact design for unbounded horizons
-/

@[expose] public section

noncomputable section

namespace Cerny180

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny124 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet Cerny179.Priced
open scoped Classical
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y : Q} {u v w z p : List A} {P : Finset Q} {S : Finset (List A)} {π : List A → ℝ}
    {a b c e k n s t x α β γ ρ ε τ L M B D T : ℝ} {f g : Q → ℝ}

namespace Deep

structure Deal (δ : A → Q → Q) (β : ℝ) (f : Q → ℝ) (S : Finset (List A))
    (π : List A → ℝ) : Prop where
  nn : ∀ u ∈ S, 0 ≤ π u
  cost : ∑ u ∈ S, π u * lengthCost u ≤ 1
  short : ∀ u, ∃ v ∈ S, run δ v = run δ u ∧ lengthCost v ≤ lengthCost u
  law : ∀ (w : List A) (y : Q) (u : List A), u ∈ S →
    (error δ w (act δ u f) y - error δ w f y)^2 / price2 β (lengthCost u) ≤
    2 * (Fintype.card Q : ℝ) *
      ∑ v ∈ S, π v * ((error δ w (act δ v f) y - error δ w f y)^2 / mult β (lengthCost v))

theorem Deal.total (h : Deal δ β f S π) : ∑ u ∈ S, π u ≤ 1 :=
  (sum_le_sum (fun u hu ↦ le_mul_of_one_le_right (h.nn u hu) (lc_ge u))).trans h.cost

theorem deal (δ : A → Q → Q) (bl : 0 ≤ β) (f : Q → ℝ) (ne : 0 < Fintype.card Q) :
    ∃ S π, Deal δ β f S π := by
  obtain ⟨S,sh⟩ := menu_set δ
  let F (u : List A) := act δ u f - f
  let b : S → Q → ℝ := fun u ↦ (Real.sqrt (price2 β (lengthCost u.val)))⁻¹ • F u.val
  obtain ⟨q,hq,tot,hb⟩ := exact_design b ne
  let π : List A → ℝ := fun u ↦ if h : u ∈ S then q ⟨u,h⟩ / lengthCost u else 0
  have eq (u : S) : π u.val = q u / lengthCost u.val := dite_eq_left u.property
  refine ⟨S,π,?_,?_,?_,?_⟩
  · intro u hu
    rw [eq ⟨u,hu⟩]
    exact div_nonneg (hq _) (lc_pos u).le
  · rw [← sum_coe_sort]
    refine le_trans (le_of_eq (sum_congr rfl ?_)) tot
    intro u _
    rw [eq,div_mul_cancel₀ _ (lc_pos _).ne']
  · intro u
    obtain ⟨v,mem,e,l⟩ := sh u
    have d : lengthCost v ≤ lengthCost u := by
      unfold lengthCost
      exact add_le_add_left (Nat.cast_le.mpr l) _
    exact ⟨v,mem,e,d⟩
  intro w y u hu
  let X : Q → ℝ := fun z ↦ if run δ w z = y then 1 else 0
  have value (v : S) :
      (X ⬝ᵥ b v)^2 = (error δ w (act δ v.val f) y - error δ w f y)^2 /
        price2 β (lengthCost v.val) := by
    have dot : X ⬝ᵥ F v.val = error δ w (act δ v.val f) y - error δ w f y := by
      rw [error,error,sub_sub_sub_cancel_right,act_apply,act_apply,← sum_sub_distrib]
      unfold dotProduct
      apply sum_congr rfl
      intro z _
      simp only [X,F,Pi.sub_apply]
      split <;> simp
    rw [show b v = (Real.sqrt (price2 β (lengthCost v.val)))⁻¹ • F v.val from rfl,
      dotProduct_smul,smul_eq_mul,dot,mul_pow,inv_pow,Real.sq_sqrt (price2_pos bl (lc_pos _)).le,
      div_eq_mul_inv,mul_comm]
  have law := hb X ⟨u,hu⟩
  simp only [value] at law
  rw [← sum_coe_sort]
  refine law.trans (le_of_eq ?_)
  congr 1
  apply sum_congr rfl
  intro v _
  rw [eq,price2]
  ring

#print axioms deal

end Deep

end Cerny180
