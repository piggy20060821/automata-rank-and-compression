/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Cancellation125

/-!
# A quantitative bound independent of the common return time
-/

@[expose] public section

noncomputable section

namespace Cerny125

open Finset Cerny104 Cerny105 Cerny123 Cerny124 Cerny110

variable {Q A : Type*} [Fintype Q] [DecidableEq Q]
    {δ : A → Q → Q} {x y z : Q} {u v w : List A}
    {f g d : Q → ℝ} {a b c h k L M R t s : ℝ}

variable {P : Finset ℕ} {p q : Q} {b' : A}

/-- The use of powersets makes the cost exponential only in the number of delays. -/
theorem delay_price (P : Finset ℕ) (w : List A) (b : A) (n : ℕ) :
    (∑ S ∈ P.powerset, |coeff S| / (1/(2:ℝ) ^ P.card) *
      (2*(n:ℝ) + (w ++ List.replicate (delay S) b).length)) ≤
      4^(P.card) * (2*n + (w.length:ℝ) + delay P) := by
  calc
    _ ≤ ∑ _S ∈ P.powerset,
        (2:ℝ)^P.card * (2*n + (w.length:ℝ) + delay P) := by
      apply sum_le_sum
      intro S m
      have e : delay S ≤ delay P := sum_le_sum_of_subset (mem_powerset.mp m)
      have o : |coeff S| = 1 := by simp [coeff,abs_pow]
      rw [o,one_div,one_div,inv_inv,List.length_append,List.length_replicate,
        Nat.cast_add,← add_assoc]
      exact mul_le_mul_of_nonneg_left (add_le_add_right (Nat.cast_le.mpr e) _) (by positivity)
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc,
        ← mul_pow]
      norm_num

/-- A time list covering every cycle gives a word in the original alphabet.
There is no requirement of equal cycle lengths or pairwise coprimality. -/
theorem Gate.cost (D : Gate δ w b' P p q) (sc : TransitiveAction δ)
    (H : Links δ p q) (size : 2 ≤ Fintype.card Q) (v : List A) :
    ∃ u, (out δ u).card ≤ (out δ v).card ∧
      2*u.length^3 ≤ 27 * Fintype.card Q ^ 3 * ((Fintype.card Q).choose 2)^2 *
        4^P.card * (2*Fintype.card Q + w.length + delay P) := by
  have z : 0 < (2:ℝ)^P.card := by positivity
  have one : 1 ≤ (2:ℝ)^P.card := one_le_pow₀ (by norm_num)
  have budget : ∑ S ∈ P.powerset, |coeff S| * (1/(2:ℝ)^P.card) ≤ 1 := by
    simp only [coeff,abs_pow,abs_neg,abs_one,one_pow,one_mul,sum_const,nsmul_eq_mul,
      card_powerset,Nat.cast_pow,Nat.cast_ofNat,one_div,mul_inv_cancel₀ z.ne',le_refl]
  obtain ⟨u,r,e⟩ := D.routes.price sc H size (r:=fun _ ↦ 1/(2:ℝ)^P.card)
    (fun _ _ ↦ by positivity) (fun _ _ ↦ (div_le_one z).mpr one) budget v
  refine ⟨u,r,?_⟩
  let n := Fintype.card Q
  let B := n.choose 2
  have y : 2*(u.length:ℝ)^3 ≤
      27*(n:ℝ)^3*(B:ℝ)^2*4^P.card*(2*n+(w.length:ℝ)+delay P) := by
    apply e.trans
    calc
      _ ≤ 27*(n * (4^P.card * (2*(n:ℝ)+(w.length:ℝ)+delay P))) *
          (n:ℝ)^2*(B:ℝ)^2 := by
        have l := delay_price P w b' n
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l (Nat.cast_nonneg n))
            (by norm_num)) (by positivity)) (by positivity)
      _ = _ := by ring
  exact_mod_cast y

#print axioms Gate.cost

end Cerny125
