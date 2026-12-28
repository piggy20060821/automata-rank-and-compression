/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Light192

/-!
# A scale separating the small and large stationary masses
-/

@[expose] public section

noncomputable section

namespace Cerny192.Light

open Finset

variable {I : Type*} [Fintype I] {q : ℕ} {A : ℝ}


/-- At most q real numbers cannot meet q+1 consecutive disjoint open intervals. -/
theorem gap (π : I → ℝ) (ha : 2 ≤ A) (hq : 1 ≤ q) (size : Fintype.card I ≤ q) :
    ∃ j ≤ q, ∀ i, 1 ≤ A^((8*q)^j) * π i ∨ π i * (A^((8*q)^j))^(8*q) ≤ 1 := by
  have oa : 1 ≤ A := by linarith
  have pa : 0 < A := by linarith
  by_contra! h
  have holes (j : Fin (q+1)) := h j.val (Nat.le_of_lt_succ j.isLt)
  choose f low high using holes
  have sep {j k : Fin (q+1)} (hj : j < k) (eq : f j = f k) : False := by
    have step : (A^((8*q)^j.val))^(8*q) ≤ A^((8*q)^k.val) := by
      rw [← pow_mul, ← pow_succ]
      exact pow_le_pow_right₀ oa (Nat.pow_le_pow_right (by omega) (show j.val + 1 ≤ k.val from hj))
    have pos : 0 < π (f j) :=
      pos_of_mul_pos_left (zero_lt_one.trans (high j)) (by positivity)
    have ge := (high j).trans_le (mul_le_mul_of_nonneg_left step pos.le)
    rw [eq, mul_comm] at ge
    exact (low k).not_ge ge.le
  have inj : Function.Injective f := by
    intro j k eq
    exact le_antisymm (le_of_not_gt fun hk ↦ sep hk eq.symm)
      (le_of_not_gt fun hj ↦ sep hj eq)
  have count := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin] at count
  omega


/-- Low-mass states have total stationary mass small enough for a block of M
steps of the decay estimate. -/
theorem partition [DecidableEq I] {B n M : ℝ} (π : I → ℝ) (law : 0 ≤ π)
    (total : ∑ i, π i = 1) (size : Fintype.card I ≤ q) (hq : 1 ≤ q)
    (pn : 0 < n) (big : 4*(q:ℝ)^3 ≤ B) (time : n ≤ M*B^(7*q))
    (split : ∀ i, 1 ≤ B*π i ∨ π i * B^(8*q) ≤ 1) :
    ∃ H : Finset I, (∀ i ∈ H, 1 ≤ B*π i) ∧
      (∑ i ∈ Hᶜ, π i) ≤ M*(1/(2*(q:ℝ)^2*n))*∑ i ∈ H, π i := by
  classical
  let H := univ.filter fun i ↦ 1 ≤ B*π i
  let D := ∑ i ∈ Hᶜ, π i
  have pq : (1:ℝ) ≤ q := by exact_mod_cast hq
  have sq : (q:ℝ) ≤ (q:ℝ)^3 := by
    simpa only [pow_one] using pow_le_pow_right₀ pq (by decide : 1 ≤ 3)
  have hb : 1 ≤ B := by linarith
  have pow (k : ℕ) (hk : 1 ≤ k) : B ≤ B^k := by
    simpa only [pow_one] using pow_le_pow_right₀ hb hk
  have pb : 0 < B := by linarith
  have pm : 0 < M := pos_of_mul_pos_left (pn.trans_le time) (by positivity)
  have low : D * B^(8*q) ≤ (q:ℝ) := by
    have size' : (Hᶜ : Finset I).card ≤ q :=
      (card_le_univ _).trans size
    calc
      _ = ∑ i ∈ Hᶜ, π i * B^(8*q) := by rw [← Finset.sum_mul]
      _ ≤ ∑ _i ∈ Hᶜ, (1:ℝ) := by
        refine sum_le_sum fun i hi ↦ (split i).resolve_left ?_
        intro hi'
        exact (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ i, hi'⟩)
      _ = ((Hᶜ : Finset I).card : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast size'
  have pd : 0 ≤ D := sum_nonneg fun i _ ↦ law i
  have ph : 1/2 ≤ ∑ i ∈ H, π i := by
    have aux : D*(2*q) ≤ (q:ℝ) := (mul_le_mul_of_nonneg_left
      (show 2*(q:ℝ) ≤ B^(8*q) from le_trans (by linarith) (pow _ (by omega))) pd).trans low
    have d : D ≤ 1/2 := by
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < q by linarith)
      linarith
    have decomp : (∑ i ∈ H, π i) + D = 1 := (sum_add_sum_compl H π).trans total
    linarith
  have bound : D * (4*(q:ℝ)^2*n) ≤ M := by
    apply le_of_mul_le_mul_right _ (show 0 < B^(8*q) by positivity)
    calc
      _ = (D*B^(8*q)) * (4*(q:ℝ)^2*n) := by ring
      _ ≤ (q:ℝ) * (4*(q:ℝ)^2*n) :=
        mul_le_mul_of_nonneg_right low (by positivity)
      _ = 4*(q:ℝ)^3*n := by ring
      _ ≤ B^q * (M*B^(7*q)) :=
        mul_le_mul (big.trans (pow q hq)) time pn.le (by positivity)
      _ = M*B^(8*q) := by
        rw [show 8*q = q + 7*q by omega, pow_add]
        ring
  refine ⟨H, fun i hi ↦ (mem_filter.mp hi).2, ?_⟩
  change D ≤ _
  calc
    D ≤ M*(1/(2*(q:ℝ)^2*n))*(1/2) := by
      rw [← mul_div_assoc, mul_one, ← mul_div_assoc, mul_one]
      rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left ph (by positivity)

end Cerny192.Light

