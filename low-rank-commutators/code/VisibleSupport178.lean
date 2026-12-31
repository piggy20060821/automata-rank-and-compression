/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Virtual178

/-!
# A small support only after restricting to the observed columns
-/

@[expose] public section

noncomputable section

namespace Cerny178

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny124
open Cerny177 Cerny177.Waves Cerny177.Quiet
open scoped Classical
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y z i : Q} {b : A} {u v w t p : List A} {B : Finset Q}
    {x β r e : ℝ} {f : Q → ℝ} {K L H M j h : ℕ}

open Function

theorem meter_agrees (a : ∀ z ∉ B, Repeats δ b v y z) (t : List A) (f : Q → ℝ) :
    meter B f (deltaMap B (ret (δ b)) (atCut δ (t++v) y)) =
      act δ (t++v) f y - virtualAt δ (ret (δ b)) f (t++v) y := by
  let G (z : Q) := f z * (atCut δ (t++v) y z - atCut δ (t++v) y (ret (δ b) z))
  change ∑ i, G (B.equivFin.symm i) = _
  rw [Equiv.sum_comp B.equivFin.symm (fun z : B ↦ G z),← sum_subtype B (fun _ ↦ Iff.rfl) G]
  have eq : ∑ z ∈ B, G z = ∑ z, G z := by
    apply sum_subset (subset_univ _)
    intro z _ nz
    simp only [G,atCut, a z nz t,sub_self,mul_zero]
  rw [eq,act_apply,virtualAt,← sum_sub_distrib]
  apply sum_congr rfl
  intro z _
  simp only [G,atCut]
  split <;> split <;> ring

theorem Stable.short_price (a : Stable δ b v y h) (support : ∀ z ∉ B, Repeats δ b v y z)
    (s : Silent δ v y f x r e) (hr : 0 < r) (hu : r < 1) (pk : 0 < K) (hk : h ≤ K)
    (lu : u.length ≤ Fintype.card Q) (lt : t.length ≤ Fintype.card Q) :
    (meter B (act δ u f) (deltaMap B (ret (δ b)) (atCut δ (t++v) y)))^2 *
        ((r^(4*K*Fintype.card Q))^2 * (1-r^2)) ≤ 4*e^2 := by
  rw [meter_agrees support,← act_cat,← List.append_assoc,sub_sq_comm]
  have p := a.discount s hr hu pk hk u t
  rw [mul_pow,mul_comm (_^2) ((_ - _)^2),mul_assoc] at p
  apply le_trans _ p
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have dur : 2*K*(∑ d ∈ periods (δ b),d)+u.length+t.length ≤ 4*K*Fintype.card Q := by
    have z := Nat.mul_le_mul_left (2*K) (periods_sum (δ b))
    have k := Nat.le_mul_of_pos_left (Fintype.card Q) pk
    nlinarith only [lu,lt,z,k]
  have pr := pow_le_pow_of_le_one hr.le hu.le dur
  have k : r^K ≤ r := (pow_le_pow_of_le_one hr.le hu.le pk).trans_eq (pow_one _)
  have l := pow_le_pow_left₀ (pow_nonneg hr.le _) k 2
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) pr 2) (sub_le_sub le_rfl l)
    (sub_nonneg.mpr (pow_le_one₀ hr.le hu.le)) (sq_nonneg _)

theorem Stable.arbitrary (a : Stable δ b v y h)
    (small : Fintype.card Q ≤ (out δ (List.replicate h b)).card + K)
    (s : Silent δ v y f x r e) (hr : 0 < r) (hu : r < 1) (pk : 0 < K) (hk : h ≤ K)
    (visible : ∃ z, run δ v z = y) (lu : u.length ≤ Fintype.card Q) (t : List A) :
    (act δ (u++t++v) f y - virtualAt δ (ret (δ b)) (act δ u f) (t++v) y)^2 *
      ((r^(4*K*Fintype.card Q))^2 * (1-r^2)) ≤ loss K * (4*e^2) := by
  let B := (out δ (List.replicate h b))ᶜ
  have sz : B.card ≤ K := by unfold B; rw [card_compl]; omega
  have yes : ∀ z ∉ B, Repeats δ b v y z :=
    fun z hz ↦ a z (by simpa only [B, mem_compl,not_not] using hz)
  have p := column_factor visible sz (ret (δ b)) t (meter B (act δ u f))
    ((r^(4*K*Fintype.card Q))^2 * (1-r^2)) (4*e^2)
    (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (pow_le_one₀ hr.le hu.le)))
    (by positivity) (by
      rintro _ ⟨w,lw,rfl⟩
      exact a.short_price yes s hr hu pk hk lu lw)
  rwa [meter_agrees yes,← act_cat,← List.append_assoc] at p

#print axioms Stable.arbitrary

end Cerny178
