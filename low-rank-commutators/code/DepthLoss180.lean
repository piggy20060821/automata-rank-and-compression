/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import DepthMix180

/-!
# Detecting violations at every word length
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

variable {I : Type*} {R : Finset I} {q zeta price : I → ℝ}

theorem bend_cost (tp : 0 < τ) (sl : 0 ≤ s) (np : 0 < n)
    (ep : 0 < ε) (bl : 0 ≤ β) (pc : ∀ i ∈ R, 0 < price i)
    (small : ε^2 ≤ τ^2 * β) (floor : 16*k ≤ s*τ) (bill : 8*n*τ*k ≤ ε^2)
    (pq : ∀ i ∈ R, 0 ≤ q i) (sum : ∑ i ∈ R, q i ≤ 1)
    (eq : (1+(∑ i ∈ R,q i)+s)*x =
      a + (∑ i ∈ R,q i*zeta i) + s*b)
    (law : ∀ i ∈ R, (zeta i - a)^2 / price2 β (price i) ≤
      2*n*∑ j ∈ R, q j*((zeta j-a)^2/mult β (price j)))
    (bad : Prop) [Decidable bad]
    (detect : bad → |x| < τ/2 → ∃ i ∈ R, ε^2 * price2 β (price i) ≤ (zeta i-a)^2) :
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
    have h5 := bend_control tp h.le np.le ep bl pc small pq sum law (detect hb h)
    have h6 := le_of_mul_le_mul_left (bill.trans h5) (show 0 < 8*n*τ by positivity)
    linarith only [h6,h3,h4]
  next => linarith only [h1,h2,h3,h4]


/-- Square-root thresholds turn linear for very long words. -/
def Fails (δ : A → Q → Q) (β ε τ : ℝ) (f g : Q → ℝ) (w : List A) (y : Q) :=
  τ/2 ≤ |error δ w g y| ∨
    ∃ u, ε^2 * price2 β (lengthCost u) ≤ (act δ (u++w) f y-act δ w f y)^2

theorem Deal.cover (h : Deal δ β f S π) (bl : 0 ≤ β)
    (large : ε^2 * price2 β (lengthCost u) ≤ (act δ (u++w) f y - act δ w f y)^2) :
    ∃ v ∈ S, ε^2 * price2 β (lengthCost v) ≤ (error δ w (act δ v f) y - error δ w f y)^2 := by
  obtain ⟨v,m,e,l⟩ := h.short u
  have same : act δ v = act δ u := by rw [act,act,e]
  refine ⟨v,m,?_⟩
  rw [error,error,sub_sub_sub_cancel_right,same,← act_cat]
  exact (mul_le_mul_of_nonneg_left (price2_mono bl (lc_pos _).le l) (sq_nonneg ε)).trans large

theorem Deal.charge (h : Deal δ β f S π) (P : Finset Q) (w : List A)
    (tp : 0 < τ) (sl : 0 ≤ s) (np : 0 < (Fintype.card Q:ℝ))
    (ep : 0 < ε) (bl : 0 ≤ β) (small : ε^2 ≤ τ^2 * β) (floor : 16*k ≤ s*τ)
    (bill : 8*(Fintype.card Q:ℝ)*τ*k ≤ ε^2) :
    let g := blend δ f S π P s
    weight S π (s/2)*loss δ P τ g w + ((P.filter (Fails δ β ε τ f g w)).card:ℝ)*k ≤
      loss δ P τ f w + (∑ u ∈ S,π u*loss δ P τ (act δ u f) w) +
      s*loss δ P τ (ones P) w := by
  intro g
  have point (y : Q) := bend_cost (R:=S) (price:=lengthCost) tp sl np ep bl
    (fun u _ ↦ lc_pos u) small
    floor bill h.nn h.total (h.mix_col P sl w y) (h.law w y) (Fails δ β ε τ f g w y)
    (fun hb hc ↦ by
      obtain ⟨u,t⟩ := hb.resolve_left (not_le.mpr hc)
      exact h.cover bl t)
  have joint := sum_le_sum (s := P) fun y _ ↦ point y
  simp only [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,← mul_sum] at joint
  rw [sum_comm (s := P) (t := S)] at joint
  simp only [← mul_sum] at joint
  exact joint

#print axioms Deal.charge

end Deep

end Cerny180
