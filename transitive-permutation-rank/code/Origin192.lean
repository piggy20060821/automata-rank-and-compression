/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Protocol192

/-!
# The physical row carried by a family of uniform counting measures
-/

@[expose] public section

noncomputable section

namespace Cerny192

open Finset Cerny104 Cerny105 Cerny110 Cerny123
open scoped Classical

namespace Many

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {C D F S T : Finset Q} {w u v p z : List A} {L n k : ℕ} {α β h e : ℝ}
    {a : List A} {f : Q → ℝ} {b q K l m t : ℕ} {ρ σ ε : ℝ}

open Cerny192.Game Cerny191.Two
variable {I J : Type*} [Fintype I] [Fintype J]

def origin (R : I → Finset Q) (π : I → ℝ) (x : Q) : ℝ :=
  ∑ i, if x ∈ R i then π i / (R i).card else 0

def coeff (R : I → Finset Q) (π : I → ℝ) (i : I) : ℝ := π i / (R i).card

variable {R : I → Finset Q} {π : I → ℝ}

omit [Fintype Q] in
theorem origin_nn (nn : 0 ≤ π) (R : I → Finset Q) : 0 ≤ origin R π := by
  intro x
  exact sum_nonneg fun i _ ↦ by
    split
    · exact div_nonneg (nn i) (Nat.cast_nonneg _)
    exact le_rfl

omit [Fintype Q] in
theorem origin_count (R : I → Finset Q) (π : I → ℝ) (S : Finset Q) :
    test S (origin R π) = ∑ i, coeff R π i * ((R i ∩ S).card:ℝ) := by
  rw [eval_test]
  simp only [origin]
  rw [sum_comm]
  refine sum_congr rfl (fun i _ ↦ ?_)
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm,filter_mem_eq_inter,inter_comm]
  rfl

omit [Fintype Q] in
theorem origin_freq (R : I → Finset Q) (π : I → ℝ) (S : Finset Q) :
    test S (origin R π) = ∑ i, π i * freq R S i := by
  rw [origin_count]
  refine sum_congr rfl (fun i _ ↦ ?_)
  unfold coeff freq
  ring

theorem origin_total (live : ∀ i, (R i).Nonempty) (tot : ∑ i, π i = 1) :
    mass (origin R π) = 1 := by
  rw [show mass (origin R π) = test univ (origin R π) from (eval_total _).symm,origin_freq,← tot]
  refine sum_congr rfl (fun i _ ↦ ?_)
  have big : 0 < ((R i).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (live i))
  rw [freq,inter_univ,div_self big.ne',mul_one]

omit [Fintype Q] in
theorem origin_positive (law : ∀ i, 0 < π i)
    (live : ∀ i, (R i).Nonempty) (i : I) {x : Q} (hx : x ∈ R i) :
    0 < origin R π x := by
  apply sum_pos'
  · intro j _
    split
    · exact div_nonneg (law j).le (Nat.cast_nonneg _)
    exact le_rfl
  refine ⟨i,mem_univ _,?_⟩
  rw [ite_eq_left hx]
  exact div_pos (law i) (Nat.cast_pos.mpr (card_pos.mpr (live i)))

#print axioms origin_total

end Many

end Cerny192
