/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import TwoPoint

/-!
# Simultaneous tests concentrate without independent seeds
-/

@[expose] public section

noncomputable section

namespace Cerny195
namespace Binary

open Finset Cerny104 Cerny105
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {f : Finset V → ℝ}
    {b p ε a : ℝ} {k : ℕ}

theorem Changes.lower_tail (h : Changes f b) (hp : Coin p) (bb : 1 ≤ b)
    (ep : 0 < ε) (eu : ε ≤ 1) (mean : a * Fintype.card V ≤ average p f) :
    average p (fun A ↦ mark (f A < (a-ε) * Fintype.card V)) ≤
      Real.exp (-(ε^2/(4*b^2))*Fintype.card V) := by
  let t := ε/(2*b^2)
  let M : ℝ := Fintype.card V
  have bp : 0 < b := by linarith
  have tp : 0 < t := by unfold t; positivity
  have cut : t*b ≤ 1 := by
    unfold t
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right eu bp.le,bb,bp]
  have mg := h.exponential hp tp.le cut univ.toList ∅
  rw [length_toList,card_univ] at mg
  let y := (a-ε)*M
  have test (A : Finset V) : mark (f A < y) ≤ Real.exp (t*y) * Real.exp (-t*f A) := by
    unfold mark
    split
    next h =>
      rw [← Real.exp_add,Real.one_le_exp_iff]
      nlinarith only [mul_le_mul_of_nonneg_left h.le tp.le]
    exact (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  refine (avg_le hp test).trans ?_
  rw [average,event_scale]
  refine (mul_le_mul_of_nonneg_left mg (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  change t*y + (-t*average p f + M*(t*b)^2) ≤ -(ε^2/(4*b^2))*M
  calc
    _ ≤ t*y + (-t*(a*M) + M*(t*b)^2) := by
      exact add_le_add_right (add_le_add_left (mul_le_mul_of_nonpos_left mean (neg_nonpos.mpr tp.le)) _) _
    _ = _ := by unfold y t; field_simp; ring

variable {g : V → V → V}

theorem score_mean (hp : Coin p) (g : V → V → V) (X : Finset V) :
    p^X.card * Fintype.card V ≤ average p (score g X) := by
  have eq : score g X = fun A ↦ ∑ u, mark (∀ x ∈ X, g x u ∈ A) := by
    funext A
    unfold score mark
    exact sum_congr rfl (fun u _ ↦ by split <;> simp [*])
  rw [eq,avg_sum p univ (fun u A ↦ mark (∀ x ∈ X, g x u ∈ A)),mul_comm]
  conv_lhs => rw [← card_univ,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro u _
  let D := X.image (fun x ↦ g x u)
  have eq' : (fun A : Finset V ↦ mark (∀ x ∈ X, g x u ∈ A)) =
      (fun A ↦ mark (∀ y ∈ D, y ∈ A)) := by
    funext A
    simp only [D,forall_mem_image]
  rw [eq',all_present]
  exact pow_le_pow_of_le_one hp.nn hp.up card_image_le

theorem score_changes (row : ∀ x, Function.Bijective (g x)) (X : Finset V) :
    Changes (score g X) X.card := by
  intro y A
  let D := X.image (fun x ↦ (Equiv.ofBijective _ (row x)).symm y)
  have point (u : V) : |(if ∀ x ∈ X, g x u ∈ insert y A then (1:ℝ) else 0) -
      (if ∀ x ∈ X, g x u ∈ A then (1:ℝ) else 0)| ≤ if u ∈ D then 1 else 0 := by
    by_cases hu : u ∈ D
    · rw [ite_eq_left hu]
      split <;> split <;> norm_num
    have miss (x) (hx : x ∈ X) : g x u ≠ y := by
      intro e
      apply hu
      exact mem_image.mpr ⟨x,hx,by rw [← e]; exact (Equiv.ofBijective _ (row x)).symm_apply_apply u⟩
    have iff : (∀ x ∈ X, g x u ∈ insert y A) ↔ (∀ x ∈ X, g x u ∈ A) :=
      forall_congr' fun x ↦ forall_congr' fun hx ↦ by simp [miss x hx]
    rw [ite_eq_right hu,if_congr iff rfl rfl,sub_self,abs_zero]
  unfold score
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun i _ ↦ point i)).trans ?_)
  rw [sum_boole]
  simpa using (card_image_le (s:=X) (f:=fun x ↦ (Equiv.ofBijective _ (row x)).symm y))

end Binary
end Cerny195
