/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Steady192

/-!
# One actual prefix pricing accuracy and all integer counts at once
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

open Light

def digits (R : I → Finset Q) (S : Finset Q) (i : I) := (R i ∩ S).card

def width (R : I → Finset Q) (S : Finset Q) := ∑ i, (digits R S i : ℝ)

def sizeRow (R : I → Finset Q) (i : I) : ℝ := (R i).card

omit [Fintype Q] in
theorem width_freq (R : I → Finset Q) (live : ∀ i, (R i).Nonempty) (S : Finset Q) :
    (∑ i, sizeRow R i * freq R S i) = width R S := by
  apply sum_congr rfl
  intro i _
  have cp : 0 < ((R i).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (live i))
  rw [sizeRow,freq,mul_div_cancel₀ _ cp.ne']
  rfl

omit [Fintype Q] in
theorem digit_le (R : I → Finset Q) (S : Finset Q) (i : I) :
    (digits R S i:ℝ) ≤ width R S :=
  single_le_sum (f:=fun j ↦ (digits R S j:ℝ)) (fun _ _ ↦ Nat.cast_nonneg _) (mem_univ i)

variable {P : Protocol δ q L I J} {π : I → ℝ} {N B M : ℕ}

/-- The price combines the accuracy of the reading and the total number of
labels. Nonnegativity is only needed in the next step. -/
theorem Steady.price (st : Steady P π) (N : ℕ) (S : Finset Q) (a b : ℝ) :
    ∃ u : List A, u.length ≤ N*L ∧
      a * test (pre δ u S) (origin P.R π) + b * width P.R (pre δ u S) ≤
        a * test S (origin P.R π) +
        b * ∑ i, sizeRow P.R i * ((step P.T)^[N] (freq P.R S)) i := by
  let c := fun i ↦ a * π i + b * sizeRow P.R i
  have split (x : I → ℝ) : ∑ i, c i * x i =
      a * (∑ i, π i * x i) + b * ∑ i, sizeRow P.R i * x i := by
    simp only [c,add_mul,mul_assoc,sum_add_distrib,mul_sum]
  obtain ⟨u,hu,h⟩ := P.choose_iter N c S
  rw [split,split,width_freq _ P.live,← origin_freq,st.mean] at h
  exact ⟨u,hu,h⟩

theorem mean_count
    (P : Protocol δ q L I J) (x : I → ℝ) (cap : ∀ i, x i ≤ (B+1:ℝ)*h)
    (norm : (Fintype.card Q:ℝ)*h ≤ M) (pay : 2*q*(B+1)*M ≤ K) :
    2 * (∑ i, sizeRow P.R i * x i) ≤ K := by
  have cp (i) : sizeRow P.R i * x i ≤ (B+1:ℝ)*M := by
    by_cases zero : x i < 0
    · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) zero.le).trans (by positivity)
    calc
      _ ≤ Fintype.card Q * x i := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (card_le_univ (P.R i))) (not_lt.mp zero)
      _ ≤ Fintype.card Q * ((B+1:ℝ)*h) :=
        mul_le_mul_of_nonneg_left (cap i) (Nat.cast_nonneg _)
      _ ≤ _ := by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left norm (by positivity)
  have bd := sum_le_sum (s:=univ) (fun i _ ↦ cp i)
  rw [sum_const,card_univ,nsmul_eq_mul] at bd
  apply (mul_le_mul_of_nonneg_left bd (show (0:ℝ) ≤ 2 by norm_num)).trans
  rw [← mul_assoc,← mul_assoc]
  exact_mod_cast (Nat.mul_le_mul_right M
    (Nat.mul_le_mul_right (B+1) (Nat.mul_le_mul_left 2 P.count))).trans pay

#print axioms Steady.price

end Many

end Cerny192
