/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import ProductPrice

/-!
# A finite budget retaining the product of the effective steps
-/

@[expose] public section

noncomputable section

namespace Cerny195
namespace Play

open Finset Cerny104 Cerny105
open scoped Classical

variable {k s t h : ℕ} {R P C B L D : ℝ}

/-- In this file s and t count the states in excess of the minimum rank. -/
theorem sample_decay (ht : 0 < t) (ts : t < s)
    (hv : min k s ≤ s-t) :
    ((s-t).choose (min k s) : ℝ) / s.choose (min k s) ≤ ticket ((k:ℝ)*t/s) := by
  have ks : k ≤ s := by omega
  rw [min_eq_left ks] at hv ⊢
  have sp : (0:ℝ) < s := Nat.cast_pos.mpr (show 0 < s by omega)
  refine (binomial_price hv (Nat.sub_le _ _) (by omega)).trans ?_
  have e : ((s-t:ℕ):ℝ) / s ≤ Real.exp (-(t:ℝ)/s) := by
    rw [Nat.cast_sub ts.le,sub_div,div_self sp.ne']
    rw [neg_div, sub_eq_neg_add]
    exact Real.add_one_le_exp _
  have z := pow_le_pow_left₀ (show 0 ≤ ((s-t:ℕ):ℝ) / s by positivity) e k
  unfold ticket
  rw [← Real.exp_nat_mul] at z
  convert z using 2
  ring

def Budget (k s : ℕ) (R B L : ℝ) : Prop :=
  ∃ (h : ℕ) (P C : ℝ), Account R h P C ∧ (k:ℝ)^h ≤ s*P ∧
    L ≤ (1+C+s*ticket R)*B

theorem Budget.stop (sp : 0 < s) (bn : 0 ≤ B) (fee : L ≤ B) :
    Budget k s R B L := by
  refine ⟨0,1,0,initial R,?_,fee.trans ?_⟩
  · rw [pow_zero,mul_one]
    exact_mod_cast sp
  have pp : 0 ≤ ticket R := (Real.exp_pos _).le
  rw [add_zero,add_mul,one_mul]
  exact le_add_of_nonneg_right (by positivity)

theorem Budget.prepend (tail : Budget k t R B L) (ht : 0 < t) (ts : t < s)
    (bn : 0 ≤ B) (fee : D ≤ ticket ((k:ℝ)*t/s)*B) : Budget k s R B (D+L) := by
  obtain ⟨h,P,C,q,prod,paid⟩ := tail
  have tr : (t:ℝ)+1 ≤ s := by exact_mod_cast ts
  have rn := (Real.exp_pos (-R)).le
  have sp : (0:ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  let a := (k:ℝ)*t/s
  have nn : 0 ≤ a := by unfold a; positivity
  have add : D+L ≤ (ticket a + (1+C+t*ticket R))*B := by
    rw [add_mul]
    exact add_le_add fee paid
  have htr : 0 ≤ ticket R := rn
  have move := mul_le_mul_of_nonneg_right tr htr
  by_cases cut : a ≤ R
  · refine ⟨h+1,a*P,C+ticket a,q.next nn cut,?_,add.trans ?_⟩
    · rw [pow_succ']
      refine (mul_le_mul_of_nonneg_left prod (Nat.cast_nonneg k)).trans_eq ?_
      unfold a
      field_simp
    apply mul_le_mul_of_nonneg_right _ bn
    linarith only [move,htr]
  refine ⟨h,P,C,q,prod.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ts.le) q.nonneg),add.trans ?_⟩
  have small : ticket a ≤ ticket R := Real.exp_le_exp.mpr (neg_le_neg (le_of_not_ge cut))
  apply mul_le_mul_of_nonneg_right _ bn
  linarith only [move,small]

end Play
end Cerny195
