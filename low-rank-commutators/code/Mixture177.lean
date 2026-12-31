/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import DesignRho177

/-!
# One design barycentre with an independent physical anchor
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

def weight (S : Finset (List A)) (π : List A → ℝ) (s : ℝ) := 1+(∑ u ∈ S, π u)+s

def mix (δ : A → Q → Q) (ρ : ℝ) (f : Q → ℝ) (S : Finset (List A))
    (π : List A → ℝ) (P : Finset Q) (s : ℝ) :=
  (weight S π s)⁻¹ •
    (f + (∑ u ∈ S, π u • moved δ ρ f u) + s • ones P)

theorem Menu.positive (h : Menu δ ρ f S π) (sl : 0 ≤ s) : 0 < weight S π s := by
  have := sum_nonneg h.nn
  unfold weight
  positivity

theorem Menu.mix_eq (h : Menu δ ρ f S π) (P : Finset Q) (sl : 0 ≤ s) :
    weight S π s • mix δ ρ f S π P s =
      f + (∑ u ∈ S, π u • moved δ ρ f u) + s • ones P := by
  rw [mix,smul_smul,mul_inv_cancel₀ (h.positive sl).ne',one_smul]

theorem Menu.mix_nn (h : Menu δ ρ f S π) (P : Finset Q)
    (sl : 0 ≤ s) (rl : 0 ≤ ρ) (ru : ρ ≤ 1) (pos : 0 ≤ f) :
    0 ≤ mix δ ρ f S π P s := by
  exact smul_nonneg (inv_pos.mpr (h.positive sl)).le
    (add_nonneg (add_nonneg pos (sum_nonneg fun u hu ↦
      smul_nonneg (h.nn u hu) (moved_pos δ rl ru pos _))) (smul_nonneg sl (ones_nonneg P)))

theorem Menu.mix_mass (h : Menu δ ρ f S π) (sl : 0 ≤ s) (mf : mass f = P.card) :
    mass (mix δ ρ f S π P s) = P.card := by
  have eq : mass (∑ u ∈ S, π u • moved δ ρ f u) = (∑ u ∈ S, π u) * mass f := by
    unfold mass
    simp only [Finset.sum_apply]
    rw [sum_comm]
    change (∑ u ∈ S, mass (π u • moved δ ρ f u)) = _
    simp only [mass_smul,moved_mass,← sum_mul]
    rfl
  apply mul_left_cancel₀ (h.positive sl).ne'
  rw [← mass_smul,h.mix_eq P sl,mass_add,mass_smul,mass_ones,mass_add,eq,mf,weight]
  ring

theorem Menu.mix_col (h : Menu δ ρ f S π) (P : Finset Q) (sl : 0 ≤ s)
    (w : List A) (y : Q) :
    weight S π s * error δ w (mix δ ρ f S π P s) y = error δ w f y +
      (∑ u ∈ S, π u * error δ w (moved δ ρ f u) y) + s * error δ w (ones P) y := by
  have t := congrArg (fun g ↦ act δ w g y) (h.mix_eq P sl)
  simp only [map_add,map_smul,map_sum,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Finset.sum_apply,weight] at t
  simp only [weight,error,mul_sub (π _) _ 1,mul_one,sum_sub_distrib]
  linarith only [t]

theorem huber_mix (tp : 0 < τ) (rl : 0 ≤ ρ) (ru : ρ ≤ 1) (a b : ℝ) :
    huber τ ((1-ρ)*a+ρ*b) ≤ (1-ρ)*huber τ a+ρ*huber τ b := by
  let z := (1-ρ)*a+ρ*b
  have l := mul_nonneg (sub_nonneg.mpr ru) (rem_pos tp z a)
  have r := mul_nonneg rl (rem_pos tp z b)
  unfold rem at l r
  change huber τ z ≤ _
  generalize hs : clipSlope τ z = k at l r
  have e : (1-ρ)*k*(a-z)+ρ*k*(b-z) = 0 := by unfold z; ring
  linarith only [l,r,e]

theorem moved_loss (δ : A → Q → Q) (tp : 0 < τ) (rl : 0 ≤ ρ) (ru : ρ ≤ 1)
    (f : Q → ℝ) (P : Finset Q) (w u : List A) :
    loss δ P τ (moved δ ρ f u) w ≤
      (1-ρ^u.length)*loss δ P τ f w + ρ^u.length*loss δ P τ f (u++w) := by
  simp only [loss,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro y _
  have e : error δ w (moved δ ρ f u) y =
      (1-ρ^u.length)*error δ w f y+ρ^u.length*error δ (u++w) f y := by
    have a := moved_error δ ρ f u w y
    unfold error at a ⊢
    linarith only [a]
  rw [e]
  exact huber_mix tp (pow_nonneg rl _) (pow_le_one₀ rl ru) _ _

#print axioms Menu.mix_mass

end Quiet

end Cerny177
