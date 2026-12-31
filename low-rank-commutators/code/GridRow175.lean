/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Residual175

/-!
# A single explicit row built from a short list and the physical indicator
-/

@[expose] public section

noncomputable section

namespace Cerny175.Grid

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny149
open scoped Classical

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {P X : Finset Q} {y : Q} {p u v w z : List A} {S : Finset (List A)} {k : ℕ}
    {τ t x b L d γ : ℝ} {f g : Q → ℝ}

/-- Blend the actual short pushes with four units of the physical row. -/
def blend (δ : A → Q → Q) (S : Finset (List A)) (P : Finset Q) (b : ℝ) (g : Q → ℝ) :=
  ((S.card:ℝ)*b + 4)⁻¹ • (b • (∑ v ∈ S, act δ v g) + (4:ℝ) • ones P)

theorem blend_eq (δ : A → Q → Q) (S : Finset (List A)) (P : Finset Q)
    (pb : 0 ≤ b) (g : Q → ℝ) :
    ((S.card:ℝ)*b + 4) • blend δ S P b g =
      b • (∑ v ∈ S, act δ v g) + (4:ℝ) • ones P := by
  have a : 0 < (S.card:ℝ)*b + 4 := by positivity
  rw [blend,smul_smul,mul_inv_cancel₀ a.ne',one_smul]

theorem blend_pos (δ : A → Q → Q) (S : Finset (List A)) (P : Finset Q)
    (pb : 0 ≤ b) (hg : 0 ≤ g) : 0 ≤ blend δ S P b g := by
  have h : 0 < (S.card:ℝ)*b + 4 := by positivity
  exact smul_nonneg (inv_pos.mpr h).le
    (add_nonneg (smul_nonneg pb (sum_nonneg fun v _ ↦ act_nonneg δ v hg))
      (smul_nonneg (by norm_num) (ones_nonneg P)))

private theorem mass_sum (δ : A → Q → Q) (S : Finset (List A)) (g : Q → ℝ) :
    mass (∑ v ∈ S, act δ v g) = (S.card:ℝ)*mass g := by
  simp only [mass,Finset.sum_apply]
  rw [sum_comm]
  change (∑ v ∈ S, mass (act δ v g)) = (S.card:ℝ)*mass g
  simp only [mass_act,sum_const,nsmul_eq_mul]

theorem blend_mass (δ : A → Q → Q) (S : Finset (List A))
    (pb : 0 ≤ b) (mg : mass g = P.card) : mass (blend δ S P b g) = P.card := by
  have h : 0 < (S.card:ℝ)*b + 4 := by positivity
  apply mul_left_cancel₀ h.ne'
  rw [← mass_smul,blend_eq _ _ _ pb,mass_add,mass_smul,mass_smul,mass_sum,mass_ones,mg]
  ring

theorem blend_error (δ : A → Q → Q) (S : Finset (List A)) (P : Finset Q)
    (pb : 0 ≤ b) (g : Q → ℝ) (w : List A) (y : Q) :
    ((S.card:ℝ)*b + 4) * error δ w (blend δ S P b g) y =
      b * (∑ v ∈ S, error δ (v++w) g y) + 4 * error δ w (ones P) y := by
  have h := congrArg (fun a ↦ act δ w a y) (blend_eq δ S P pb g)
  simp only [map_add,map_smul,map_sum,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Finset.sum_apply] at h
  simp only [error,sum_sub_distrib,sum_const,nsmul_eq_mul,act_cat]
  linarith only [h]

/-- Huber error summed over the prescribed outputs. -/
def loss (δ : A → Q → Q) (P : Finset Q) (τ : ℝ) (f : Q → ℝ) (w : List A) :=
  ∑ y ∈ P, huber τ (error δ w f y)

theorem loss_pos (δ : A → Q → Q) (P : Finset Q) (hp : 0 < τ)
    (f : Q → ℝ) (w : List A) : 0 ≤ loss δ P τ f w := sum_nonneg fun _ _ ↦ huber_pos hp _

theorem blend_charge (fr : Frame δ g S) (mg : 0 < mass g)
    (grid : OnGrid k g) (hk : 0 < k) (hp : 0 < τ) (small : 2*(k:ℝ)*τ ≤ 1)
    (P : Finset Q) (z w : List A) :
    ((S.card:ℝ)*(k*τ)+2)*loss δ P τ (blend δ S P (k*τ) g) w +
        ((P.card:ℝ) - (out δ z).card)*(τ/4) ≤
      (k:ℝ)*τ*(∑ v ∈ S, loss δ P τ g (v++w)) + 4*loss δ P τ (ones P) w := by
  have a : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have h := sum_le_sum (s := P) fun y _ ↦ single_charge hp a small
    (blend_error δ S P (mul_pos a hp).le g w y)
    (y ∉ out δ (z++w)) (detect fr mg grid hk)
  have l : (P.card:ℝ) - (out δ z).card ≤
      ((P.filter fun y ↦ y ∉ out δ (z++w)).card:ℝ) := by
    rw [sub_le_iff_le_add]
    rw [← Nat.cast_add]
    apply Nat.cast_le.mpr
    have c := card_filter_add_card_filter_not (s := P) (fun y ↦ y ∈ out δ (z++w))
    have s : (P.filter fun y ↦ y ∈ out δ (z++w)) ⊆ out δ (z++w) :=
      fun _ h ↦ (mem_filter.mp h).2
    have eq := (card_le_card s).trans (show (out δ (z++w)).card ≤ (out δ z).card by
      rw [out_append]; exact go_le ..)
    omega
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul] at h
  unfold loss
  rw [sum_comm (s := S) (t := P)]
  exact (add_le_add_right (mul_le_mul_of_nonneg_right l (by positivity)) _).trans h

#print axioms blend_charge

end Cerny175.Grid
