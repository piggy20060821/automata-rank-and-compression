/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import SupportLaw178

/-!
# Paid mixtures of indicators and their mass deficit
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

theorem Orbit.design (orig : Orbit δ P 1 d f) (h : Menu δ ρ f S π)
    (sl : 0 ≤ s) (rl : 0 ≤ ρ) (ru : ρ ≤ 1) (hl : 1 ≤ B*(1-ρ)) (bp : 0 ≤ B) :
    ∃ g r, Orbit δ P 1 r g ∧ g ≤ mix δ ρ f S π P s ∧
      weight S π s * r = (1+∑ u ∈ S,π u)*d+B := by
  choose a good le using orig.discount rl ru hl
  have plus := orig.add (Orbit.batch S π a h.nn (fun i _ ↦ good i))
  have anchor := Orbit.scale s sl (Orbit.play (δ:=δ) (P:=P) [])
  simp only [go_nil,List.length_nil,Nat.cast_zero,mul_zero,mul_one] at anchor
  have all := plus.add anchor
  have pos := h.positive sl
  have total : d + (∑ u ∈ S,π u) * (d+B) + 0 ≤ (1+∑ u ∈ S,π u)*d+B := by
    linarith only [mul_le_of_le_one_left bp h.total]
  have normalized := Orbit.scale _ (inv_pos.mpr pos).le (all.raise total)
  rw [show (weight S π s)⁻¹*(1+(∑ u ∈ S,π u)+s) = 1 from inv_mul_cancel₀ pos.ne'] at normalized
  refine ⟨_,_,normalized,?_,mul_inv_cancel_left₀ pos.ne' _⟩
  unfold mix
  refine smul_le_smul_of_nonneg_left (add_le_add_left (add_le_add_right ?_ _) _) (by positivity)
  exact sum_le_sum fun i hi ↦ smul_le_smul_of_nonneg_left (le i) (h.nn i hi)

theorem exact_mass (h : Menu δ ρ f S π) (P : Finset Q) (sl : 0 ≤ s) :
    weight S π s * mass (mix δ ρ f S π P s) =
      (1+∑ u ∈ S,π u)*mass f+s*P.card := by
  have eq : mass (∑ u ∈ S, π u • moved δ ρ f u) = (∑ u ∈ S, π u) * mass f := by
    unfold mass
    simp only [Finset.sum_apply]
    rw [sum_comm]
    change (∑ u ∈ S, mass (π u • moved δ ρ f u)) = _
    simp only [mass_smul,moved_mass,← sum_mul]
    rfl
  rw [← mass_smul,h.mix_eq P sl,mass_add,mass_smul,mass_ones,mass_add,eq]
  ring

/-- γd pays the total cost. A word much cheaper than the price of its
actual losses leaves little remaining budget in the second summand. -/
def penalty (P : Finset Q) (κ γ d : ℝ) (f : Q → ℝ) : ℝ :=
  γ*d+κ*(γ*d+mass f-P.card)

theorem Orbit.lower (h : Orbit δ P 1 d f) (guard : Hard δ P γ)
    (gp : 0 ≤ γ) (kp : 0 ≤ κ) : 0 ≤ γ*d ∧ γ*d ≤ penalty P κ γ d f := by
  obtain ⟨_,dp,_,_,t⟩ := h.info guard gp
  rw [one_mul] at t
  exact ⟨mul_nonneg gp dp,le_add_of_nonneg_right (mul_nonneg kp (by linarith only [t]))⟩

theorem Orbit.nonneg (h : Orbit δ P 1 d f) (guard : Hard δ P γ)
    (gp : 0 ≤ γ) (kp : 0 ≤ κ) : 0 ≤ penalty P κ γ d f :=
  (h.lower guard gp kp).1.trans (h.lower guard gp kp).2

#print axioms Orbit.design
#print axioms Orbit.lower

end Cerny178.Physical
