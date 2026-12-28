/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import TestCounts150

/-!
# An upper law bounds every later weighted excess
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


/-- The integer gain of a single inverse test over its baseline k. -/
def extra (δ : A → Q → Q) (k : ℕ) (M : I → Finset Q) (u : List A) (i : I) :=
  (inv δ (M i) u).card - k

/-- The total gain on the retained, unweighted tests. -/
def score (δ : A → Q → Q) (k : ℕ) (M : I → Finset Q) (P : Finset I) (u : List A) :=
  ∑ i ∈ P, extra δ k M u i

variable [Fintype I]

/-- If no count has dropped, their expected excess is small for every common prefix. -/
theorem upper_extra (pn : 0 < Fintype.card Q) (pt : 0 < T)
    (size : F.card = k) (toll : Fintype.card Q*k ≤ T*G)
    (law : Law p) (even : EvenTest δ F W p T)
    (safe : ∀ i, k ≤ (inv δ F (u++W i)).card) :
    (Fintype.card Q : ℝ) * avg p
      (fun i ↦ (extra δ k (fun i ↦ inv δ F (W i)) u i : ℝ)) ≤ G := by
  have high := even.upper univ u
  rw [card_univ,size] at high
  have eq (i) : (extra δ k (fun i ↦ inv δ F (W i)) u i : ℝ) =
      sample δ F univ u W i - k := by
    rw [extra, ← inv_cat, Nat.cast_sub (safe i)]
    rfl
  simp_rw [eq]
  rw [avg_sub, law.constant]
  have room : (Fintype.card Q:ℝ)*k ≤ (T:ℝ)*G := by exact_mod_cast toll
  have a : (T:ℝ) * avg p (sample δ F univ u W) ≤ ((T:ℝ)+1)*k := by
    apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card Q:ℝ) by positivity)
    simpa only [← mul_assoc] using high
  apply le_of_mul_le_mul_left _ (show 0 < (T:ℝ) by positivity)
  linarith only [room, mul_le_mul_of_nonneg_left a
    (show 0 ≤ (Fintype.card Q:ℝ) by positivity)]

/-- Retaining only atoms of frequency at least 1/(2(n+1)) turns the preceding
weighted estimate into an integer bound. -/
theorem retained_bound (pn : 0 < n) (law : Law p) {f : I → ℕ}
    (heavy : ∀ i ∈ P, 1 ≤ (2:ℝ)*(n+1)*p i)
    (cost : (n:ℝ) * avg p (fun i ↦ (f i : ℝ)) ≤ G) :
    ∑ i ∈ P, f i ≤ 4*G := by
  have scale : (2:ℝ)*(n+1) ≤ 4*n := by
    have h : (1:ℝ) ≤ n := by exact_mod_cast pn
    linarith
  have le : ∑ i ∈ P, (f i : ℝ) ≤ 4*G := calc
    _ ≤ ∑ i ∈ P, 4*n*(p i*(f i:ℝ)) := by
      refine sum_le_sum fun i hi ↦ ?_
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (by positivity) ((heavy i hi).trans
        (mul_le_mul_of_nonneg_right scale (law.1 i)))
    _ ≤ ∑ i, 4*n*(p i*(f i:ℝ)) :=
      sum_le_univ_sum_of_nonneg fun i ↦ mul_nonneg (by positivity)
        (mul_nonneg (law.1 i) (by positivity))
    _ ≤ _ := by rw [← mul_sum, mul_assoc]; exact mul_le_mul_of_nonneg_left cost (by norm_num)
  exact_mod_cast le

/-- The well-weighted atoms with zero initial excess retain at least one quarter
of the total probability. -/
theorem retained_mass (pn : 0 < n) (room : 8*G ≤ n) (size : Fintype.card I ≤ n+1)
    (law : Law p) {f : I → ℕ}
    (cost : (n:ℝ) * avg p (fun i ↦ (f i : ℝ)) ≤ G)
    (included : ∀ i, 1 ≤ (2:ℝ)*(n+1)*p i → f i = 0 → i ∈ R) :
    (1:ℝ) ≤ 4*∑ i ∈ R, p i := by
  let a := (2:ℝ)*(n+1)
  have pa : 0 < a := by dsimp only [a]; positivity
  have split (i : I) :
      a*p i ≤ a*(if i ∈ R then p i else 0) + 1 + a*(p i*(f i:ℝ)) := by
    have p0 : 0 ≤ p i := law.1 i
    split
    · exact le_trans (le_add_of_nonneg_right zero_le_one)
        (le_add_of_nonneg_right (by positivity))
    · rename_i miss
      rw [mul_zero, zero_add]
      by_cases zero : f i = 0
      · have h : a*p i < 1 := lt_of_not_ge fun hi ↦ miss (included i hi zero)
        exact h.le.trans (le_add_of_nonneg_right (by positivity))
      · have pf : (1:ℝ) ≤ f i := by exact_mod_cast Nat.pos_of_ne_zero zero
        exact (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right p0 pf) pa.le).trans
          (le_add_of_nonneg_left zero_le_one)
  have h := sum_le_sum (s := univ) (fun i _ ↦ split i)
  simp only [sum_add_distrib, ← mul_sum, law.2, mul_one, sum_const, card_univ,
    nsmul_eq_mul, ← sum_filter, filter_mem_eq_inter, univ_inter] at h
  have mass : avg p (fun i ↦ (f i:ℝ)) ≤ 1/8 := by
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by positivity)
    have low : (8:ℝ)*G ≤ n := by exact_mod_cast room
    linarith
  have l : (Fintype.card I:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast size
  apply le_of_mul_le_mul_left _ pa
  have aeq : a = 2*((n:ℝ)+1) := rfl
  unfold avg at mass
  linarith only [h,l,aeq,mul_le_mul_of_nonneg_left mass pa.le,pa]

end Cerny193.Activity

