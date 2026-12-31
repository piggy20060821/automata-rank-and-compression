/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Divisor169

/-!
# A signed comparison whose price uses the difference of nested ranks
-/

@[expose] public section

noncomputable section

namespace Cerny173.Scale

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny167 Cerny169
open scoped Classical

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {R X : Finset Q} {p z : List A} {n k L e c U V W T d a : ℕ}
    {ρ γ : ℝ}

/-- Only the sources outside the smaller image enter the initial positive budget. -/
theorem short_spread [Nonempty Q] (sc : TransitiveAction δ) (sub : X ⊆ R)
    (pd : 0 < d) (size : R.card = X.card + d)
    (bal : (ρ-1)*X.card = 2*(d:ℝ)) (pr : 1 ≤ ρ)
    (pay : (Fintype.card Q:ℝ)*γ = d) :
    Spread δ (ones R - ρ • ones X) (2*Fintype.card Q*(Fintype.card Q-1)) γ := by
  have pg : 0 < γ := by
    by_contra! bad
    have h := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ (Fintype.card Q:ℝ) by positivity) bad
    rw [pay] at h
    exact not_lt.mpr h (by positivity)
  have diff : (R \ X).card = d := by rw [card_sdiff_of_subset sub]; omega
  have eq : ones R - ρ • ones X = ones (R \ X) - (ρ-1) • ones X := by
    funext x
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,ones,mem_sdiff]
    by_cases hx : x ∈ X
    · simp [hx,sub hx]
    simp [hx]
  rw [eq]
  apply compare_all sc pg le_rfl (sub_nonneg.mpr pr)
  · rw [pay,bal,diff]
    linarith
  rw [diff]
  push_cast
  linarith only [pay,pg]

/-- Convert the same signed comparison to a bound on every cut. -/
theorem short_control (m : TwoLoss δ R X p z L e c)
    (b : Spread δ (ones R - ρ • ones X) L γ) (pr : 0 ≤ ρ) :
    CutBound δ R z ρ (e+γ+ρ*c) := by
  intro S
  let Y := sources δ univ (p++z) S
  let H := sources δ R z S
  have low (w : List A) (cost : w.length ≤ L) :
      H.card-e ≤ (sources δ R w Y).card := by
    have h := lower_sources (m.stays w cost) (m.first w cost)
      (show H ⊆ R from filter_subset ..)
    rw [Nat.sub_le_iff_le_add]
    apply le_trans h
    apply Nat.add_le_add_right
    apply card_le_card
    intro x hx
    obtain ⟨xr,q⟩ := mem_sources.mp hx
    have sub := (mem_sources.mp q).2
    unfold Y
    rw [precomp,← List.append_assoc]
    exact mem_sources.mpr ⟨xr,by rwa [run_cat]⟩
  have high (w : List A) (cost : w.length ≤ L) :
      (sources δ X w Y).card ≤ S.card+c := by
    unfold Y
    rw [precomp,← List.append_assoc]
    exact (upper_sources (Subset.refl _) (m.second w cost) S).trans
      (Nat.add_le_add_right (card_le_card inter_subset_left) _)
  have h := b.compare low high pr
  have u : (H.card:ℝ) ≤ ((H.card-e:ℕ):ℝ)+e := by
    exact_mod_cast (show H.card ≤ H.card-e+e by omega)
  rw [Nat.cast_add] at h
  unfold H at *
  linarith only [u,h]

#print axioms short_control

private theorem near_one {m r : ℝ} (pm : 0 ≤ m) (pd : 0 < d) (size : r = m + d)
    (pay : m*γ ≤ d) (bal : (ρ-1)*m = 2*(d:ℝ))
    (cut : (r-m)*(2-ρ) ≤ e+γ+ρ*c) :
    m*d ≤ m*(e+c)+3*((d:ℝ)+c)^2 := by
  have h : (d:ℝ)*(2-ρ) ≤ e+γ+ρ*c := by rwa [size,add_sub_cancel_left] at cut
  have br : m*d ≤ m*(e+c)+2*(d:ℝ)*(d+c)+d := by
    linarith only [pay,mul_le_mul_of_nonneg_left h pm,
      congrArg (fun t ↦ t*((d:ℝ)+c)) bal]
  have one : 1 ≤ (d:ℝ) := by exact_mod_cast pd
  have cp : 0 ≤ (c:ℝ) := by positivity
  nlinarith only [br,one,cp,mul_nonneg cp (show 0 ≤ (d:ℝ) by positivity),
    mul_nonneg (sub_nonneg.mpr one) (show 0 ≤ (d:ℝ) by positivity),
    sq_nonneg (c:ℝ)]

/-- The comparison for nested images has a quadratic remainder and uses at most
twice the square of the state count for mixing. -/
theorem nested [Nonempty Q] (sc : TransitiveAction δ) (sub : X ⊆ R)
    (size : R.card = X.card + d) (px : 0 < X.card) (inside : go δ R z ⊆ X)
    (m : TwoLoss δ R X p z (2*Fintype.card Q*(Fintype.card Q-1)) e c) :
    X.card*d ≤ X.card*(e+c)+3*(d+c)^2 := by
  by_cases pd : 0 < d
  · let γ := (d:ℝ)/Fintype.card Q
    let ρ := 1+2*(d:ℝ)/X.card
    have pg : 0 < γ := by unfold γ; positivity
    have pr : 1 ≤ ρ := le_add_of_nonneg_right (by positivity)
    have pay : (Fintype.card Q:ℝ)*γ = d := by
      unfold γ
      rw [mul_div_cancel₀ _ (by positivity)]
    have bal : (ρ-1)*X.card = 2*(d:ℝ) := by
      unfold ρ
      rw [add_sub_cancel_left,div_mul_cancel₀ _ (by positivity)]
    have b := short_spread sc sub pd size bal pr pay
    have cb := short_control m b (by linarith : 0 ≤ ρ)
    have cut : ((R.card:ℝ)-X.card)*(2-ρ) ≤ e+γ+ρ*c := by
      by_cases hi : ρ ≤ 2
      · have z := cb.integral (k:=1) inside (by norm_num; exact pr) (by norm_num; exact hi)
        norm_num at z
        exact z
      exact (mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card sub)))
        (sub_nonpos.mpr (le_of_not_ge hi))).trans (by positivity)
    have pay' : (X.card:ℝ)*γ ≤ d := by
      rw [← pay]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ X)) pg.le
    have final := near_one (by positivity) pd
      (show (R.card:ℝ) = X.card + (d:ℝ) by exact_mod_cast size) pay' bal cut
    exact_mod_cast final
  simp [Nat.eq_zero_of_not_pos pd]

#print axioms nested

end Cerny173.Scale
