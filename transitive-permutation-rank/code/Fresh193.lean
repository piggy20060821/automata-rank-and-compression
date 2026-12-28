/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import ActiveTests193

/-!
# One fresh prefix controls the sum of all old losses
-/

@[expose] public section

noncomputable section

namespace Cerny193.Activity

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny150
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F : Finset Q} {u v w : List A}
    {n m k j t H L B J K T G N C : ℕ}
    {I : Type*} {P R Z : Finset I} {p : I → ℝ} {W : I → List A} {M : I → Finset Q}


variable {D : Finset (List A)}

/-- One word works for the sum over all detectors. This estimate uses only the
lower part of the fresh law, even when the detectors are not permutations. -/
theorem spare (pn : 0 < Fintype.card Q)
    (room : D.card * Y.card < T * j)
    (fresh : 0 < Y.card → HasLaw δ Y T C) :
    ∃ v : List A, v.length ≤ C ∧
      D.card*Y.card < (∑ b ∈ D, (inv δ Y (b++v)).card) + j := by
  by_cases empty : Y.card = 0
  · rw [empty,mul_zero] at room
    have pj : 0 < j := Nat.pos_of_ne_zero fun ej ↦ by simp [ej] at room
    refine ⟨[],Nat.zero_le _,?_⟩
    rw [empty,mul_zero]
    exact pj.trans_le (Nat.le_add_left _ _)
  obtain ⟨I,inst,W,p,_,law,short,even⟩ := fresh (Nat.pos_of_ne_zero empty)
  have lower (b : List A) : ((T:ℝ)-1)*Y.card ≤ T * avg p (sample δ Y univ b W) := by
    apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card Q:ℝ) by positivity)
    simpa only [card_univ,← mul_assoc] using even.lower univ b
  have total := sum_le_sum (s:=D) fun b _ ↦ lower b
  rw [sum_const,nsmul_eq_mul,← mul_sum] at total
  have swap : ∑ b ∈ D, avg p (sample δ Y univ b W) =
      avg p (fun i ↦ ∑ b ∈ D, sample δ Y univ b W i) := by
    simp only [avg,mul_sum]
    rw [sum_comm]
  rw [swap] at total
  by_contra! no
  have high (i) : (∑ b ∈ D, sample δ Y univ b W i) + j ≤ (D.card:ℝ)*Y.card := by
    change (∑ b ∈ D, ((inv δ Y (b++W i)).card:ℝ)) + j ≤ (D.card:ℝ)*Y.card
    exact_mod_cast no (W i) (short i)
  have limit := law.mono high
  rw [avg_add,law.constant,law.constant] at limit
  have budget : (D.card:ℝ)*Y.card < (T:ℝ)*j := by exact_mod_cast room
  linarith only [total,budget,mul_le_mul_of_nonneg_left limit
    (show 0 ≤ (T:ℝ) by positivity)]

/-- Every inactive test gains at some detector. Multiple tests can use the
same detector. The detector is only chosen after summing the gains. -/
theorem new_gain
    (sense : ∀ S : Finset Q, (∀ b ∈ D, k ≤ (inv δ S b).card) →
      ∃ b ∈ D, k < (inv δ S b).card)
    (safe : ∀ b ∈ D, ∀ i, k ≤ (inv δ (M i) (b++w)).card)
    (R : Finset I) :
    R.card ≤ ∑ b ∈ D, score δ k M R (b++w) := by
  unfold score
  rw [sum_comm]
  have one (i : I) : 1 ≤ ∑ b ∈ D, extra δ k M (b++w) i := by
    obtain ⟨b,hb,high⟩ := sense (inv δ (M i) w)
      (fun b hb ↦ by rw [← inv_cat]; exact safe b hb i)
    rw [← inv_cat] at high
    have h : 1 ≤ extra δ k M (b++w) i := by unfold extra; omega
    exact h.trans (single_le_sum (f:=fun b ↦ extra δ k M (b++w) i)
      (fun _ _ ↦ Nat.zero_le _) hb)
  simpa using sum_le_sum (s:=R) fun i _ ↦ one i

end Cerny193.Activity
