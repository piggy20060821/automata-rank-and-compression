/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Central177
public import Mixture177

/-!
# A single charge for each discounted large displacement
-/

@[expose] public section

noncomputable section

namespace Cerny177

open Finset Cerny104 Cerny105 Cerny123 Cerny149 Cerny174.Events Cerny175.Grid Cerny176.Design
open scoped Classical
universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y : Q} {u v w z p : List A} {P : Finset Q} {S : Finset (List A)} {π : List A → ℝ}
    {a b c e k n s t x α β γ ρ ε τ L M B D : ℝ} {f g : Q → ℝ}

namespace Quiet

variable {I : Type*} {R : Finset I} {q zeta : I → ℝ}
theorem tangent_sum (eq : (1+(∑ i ∈ R,q i)+s)*x =
    a + (∑ i ∈ R,q i*zeta i) + s*b) :
    (1+(∑ i ∈ R,q i)+s)*huber τ x + rem τ x a +
      (∑ i ∈ R,q i*rem τ x (zeta i)) + s*rem τ x b =
       huber τ a + (∑ i ∈ R,q i*huber τ (zeta i)) + s*huber τ b := by
  simp only [rem,mul_sub (q _),mul_left_comm (q _) (clipSlope τ x),sum_sub_distrib,
    ← sum_mul,← mul_sum]
  linear_combination clipSlope τ x * eq

theorem point_charge (tp : 0 < τ) (sl : 0 ≤ s) (np : 0 < n)
    (ep : 0 < ε) (small : ε ≤ τ) (floor : 16*k ≤ s*τ) (bill : 8*n*τ*k ≤ ε^2)
    (pq : ∀ i ∈ R, 0 ≤ q i) (sum : ∑ i ∈ R, q i ≤ 1)
    (eq : (1+(∑ i ∈ R,q i)+s)*x =
      a + (∑ i ∈ R,q i*zeta i) + s*b)
    (law : ∀ i ∈ R, (zeta i - a)^2 ≤ 2*n*∑ j ∈ R, q j*(zeta j-a)^2)
    (bad : Prop) [Decidable bad]
    (detect : bad → |x| < τ/2 → ∃ i ∈ R, ε ≤ |zeta i-a|) :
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
    have h5 := control tp h.le np.le ep small pq sum law (detect hb h)
    have h6 := le_of_mul_le_mul_left (bill.trans h5) (show 0 < 8*n*τ by positivity)
    linarith only [h6,h3,h4]
  next => linarith only [h1,h2,h3,h4]

/-- Both the central load and the comparison range are charged.
The centre row g is allowed to differ from the row f being observed. -/
def Bad (δ : A → Q → Q) (ρ ε τ : ℝ) (f g : Q → ℝ) (w : List A) (y : Q) :=
  τ/2 ≤ |error δ w g y| ∨
    ∃ u, ε ≤ |act δ (u++w) f y-act δ w f y| * ρ^u.length

theorem Menu.charge (h : Menu δ ρ f S π) (P : Finset Q) (w : List A)
    (tp : 0 < τ) (sl : 0 ≤ s) (np : 0 < (Fintype.card Q:ℝ)) (rl : 0 ≤ ρ) (ru : ρ ≤ 1)
    (ep : 0 < ε) (small : ε ≤ τ) (floor : 16*k ≤ s*τ)
    (bill : 8*(Fintype.card Q:ℝ)*τ*k ≤ ε^2) :
    let g := mix δ ρ f S π P s
    weight S π (s/2)*loss δ P τ g w + ((P.filter (Bad δ ρ ε τ f g w)).card:ℝ)*k ≤
      loss δ P τ f w + (∑ u ∈ S,π u*loss δ P τ (moved δ ρ f u) w) +
      s*loss δ P τ (ones P) w := by
  intro g
  have point (y : Q) := point_charge tp sl np ep small floor bill h.nn h.total
    (h.mix_col P sl w y) (h.law w y) (Bad δ ρ ε τ f g w y)
    (fun hb hc ↦ by
      obtain ⟨u,t⟩ := hb.resolve_left (not_le.mpr hc)
      exact h.cover rl ru t)
  have joint := sum_le_sum (s := P) fun y _ ↦ point y
  simp only [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,← mul_sum] at joint
  rw [sum_comm (s := P) (t := S)] at joint
  simp only [← mul_sum] at joint
  exact joint

#print axioms Menu.charge

end Quiet

end Cerny177
