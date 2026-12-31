/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import PriceMix179

/-!
# Cost per bad column for all word lengths simultaneously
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

variable {I : Type*} {R : Finset I} {q zeta price : I → ℝ}

theorem point_cost (tp : 0 < τ) (sl : 0 ≤ s) (np : 0 < n)
    (ep : 0 < ε) (pc : ∀ i ∈ R, 0 < price i)
    (small : ∀ i ∈ R, ε^2 * price i ≤ τ^2) (floor : 16*k ≤ s*τ) (bill : 8*n*τ*k ≤ ε^2)
    (pq : ∀ i ∈ R, 0 ≤ q i) (sum : ∑ i ∈ R, q i ≤ 1)
    (eq : (1+(∑ i ∈ R,q i)+s)*x =
      a + (∑ i ∈ R,q i*zeta i) + s*b)
    (law : ∀ i ∈ R, (zeta i - a)^2 / price i ≤ 2*n*∑ j ∈ R, q j*(zeta j-a)^2)
    (bad : Prop) [Decidable bad]
    (detect : bad → |x| < τ/2 → ∃ i ∈ R, ε^2 * price i ≤ (zeta i-a)^2) :
    (1+(∑ i ∈ R,q i)+s/2)*huber τ x + (if bad then k else 0) ≤
       huber τ a + (∑ i ∈ R,q i*huber τ (zeta i)) + s*huber τ b := by
  rw [← tangent_sum eq]
  have h1 := rem_pos tp x a
  have h2 : 0 ≤ ∑ i ∈ R, q i * rem τ x (zeta i) :=
    sum_nonneg fun i hi ↦ mul_nonneg (pq i hi) (rem_pos tp _ _)
  have h3 := mul_nonneg sl (rem_pos tp x b)
  have h4 := mul_nonneg sl (huber_pos tp x)
  split
  next hb =>
    rcases le_or_gt (τ/2) |x| with h|h
    · linarith only [floor,mul_le_mul_of_nonneg_left (huber_large tp h) sl,h1,h2,h3]
    have h5 := priced_control tp h.le np.le ep pc small pq sum law (detect hb h)
    have h6 := le_of_mul_le_mul_left (bill.trans h5) (show 0 < 8*n*τ by positivity)
    linarith only [h6,h3,h4]
  next => linarith only [h1,h2,h3,h4]


/-- Thresholds increase as the square root of the cost of the inserted word. -/
def Outlier (δ : A → Q → Q) (T ε τ : ℝ) (f g : Q → ℝ) (w : List A) (y : Q) :=
  τ/2 ≤ |error δ w g y| ∨
    ∃ u, lengthCost u ≤ T ∧ ε^2 * lengthCost u ≤ (act δ (u++w) f y-act δ w f y)^2

theorem Plan.cover (h : Plan δ T f S π) (cheap : lengthCost u ≤ T)
    (large : ε^2 * lengthCost u ≤ (act δ (u++w) f y - act δ w f y)^2) :
    ∃ v ∈ S, ε^2 * lengthCost v ≤ (error δ w (act δ v f) y - error δ w f y)^2 := by
  obtain ⟨v,m,e,l⟩ := h.short u cheap
  have same : act δ v = act δ u := by rw [act,act,e]
  refine ⟨v,m,?_⟩
  rw [error,error,sub_sub_sub_cancel_right,same,← act_cat]
  exact (mul_le_mul_of_nonneg_left l (sq_nonneg ε)).trans large

theorem Plan.charge (h : Plan δ T f S π) (P : Finset Q) (w : List A)
    (tp : 0 < τ) (sl : 0 ≤ s) (np : 0 < (Fintype.card Q:ℝ))
    (ep : 0 < ε) (small : ε^2 * T ≤ τ^2) (floor : 16*k ≤ s*τ)
    (bill : 8*(Fintype.card Q:ℝ)*τ*k ≤ ε^2) :
    let g := blend δ f S π P s
    weight S π (s/2)*loss δ P τ g w + ((P.filter (Outlier δ T ε τ f g w)).card:ℝ)*k ≤
      loss δ P τ f w + (∑ u ∈ S,π u*loss δ P τ (act δ u f) w) +
      s*loss δ P τ (ones P) w := by
  intro g
  have point (y : Q) := point_cost (R:=S) (price:=lengthCost) tp sl np ep
    (fun u _ ↦ lc_pos u)
    (fun u hu ↦ (mul_le_mul_of_nonneg_left (h.size u hu) (sq_nonneg ε)).trans small)
    floor bill h.nn h.total (h.mix_col P sl w y) (h.law w y) (Outlier δ T ε τ f g w y)
    (fun hb hc ↦ by
      obtain ⟨u,c,t⟩ := hb.resolve_left (not_le.mpr hc)
      exact h.cover c t)
  have joint := sum_le_sum (s := P) fun y _ ↦ point y
  simp only [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,← mul_sum] at joint
  rw [sum_comm (s := P) (t := S)] at joint
  simp only [← mul_sum] at joint
  exact joint

#print axioms Plan.charge

end Priced

end Cerny179
