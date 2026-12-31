/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Cancel177
public import Mathlib.Algebra.Ring.GeomSum

/-!
# Recovery using the first few positive samples and a bounded tail
-/

@[expose] public section

noncomputable section

namespace Cerny177.Waves

open Finset
open scoped Classical

variable {a b : ℕ → ℝ} {r x y : ℝ} {d j n k N : ℕ} {P : Finset ℕ}

variable {g : ℕ → ℝ} {m e z : ℝ}

theorem window (hr : 0 ≤ r) (hu : r ≤ 1)
    (small : ∀ i < n, |g (j+i)| ≤ e) :
    (∑ i ∈ range n, (r^(j+i) * g (j+i))^2) * (1-r^2) ≤ (r^j*e)^2 := by
  have t : 0 ≤ 1-r^2 := sub_nonneg.mpr (pow_le_one₀ hr hu)
  apply le_trans (b := ((r^j*e)^2 * ∑ i ∈ range n, (r^2)^i) * (1-r^2))
  · apply mul_le_mul_of_nonneg_right _ t
    rw [mul_sum]
    refine sum_le_sum fun i hi ↦ ?_
    rw [pow_add, mul_pow, mul_pow, mul_pow, ← pow_mul r 2 i,
      Nat.mul_comm 2 i, pow_mul]
    have b : (g (j+i))^2 ≤ e^2 := sq_le_sq.mpr ((small i (mem_range.mp hi)).trans
      (le_abs_self _))
    exact le_trans (mul_le_mul_of_nonneg_left b (by positivity)) (le_of_eq (by ring))
  rw [mul_assoc, geom_sum_mul_neg]
  exact mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ (by positivity))

theorem samples (hr : 0 ≤ r) (hu : r ≤ 1) (h : ∀ i < n, |g (i+1)| ≤ e)
    (b : ∀ i ≥ n, |g (i+1)| ≤ m) (N : ℕ) :
    (∑ i ∈ range (n+N), (r^(i+1) * g (i+1))^2) * (1-r^2) ≤
      (r*e)^2 + (r^(n+1)*m)^2 := by
  have w := window (g := g) (n := n) (j := 1) (e := e) hr hu
    (fun i hi ↦ by simpa only [Nat.add_comm 1] using h i hi)
  have t := window (g := g) (n := N) (j := n+1) (e := m) hr hu
    (fun i _ ↦ by rw [Nat.add_right_comm]; exact b _ (by omega))
  rw [sum_range_add, add_mul]
  apply add_le_add
  · simpa only [Nat.add_comm 1,pow_one] using w
  · simpa only [Nat.add_right_comm n 1] using t

theorem readAt_succ (ha : Ends a) (r : ℝ) (g : ℕ → ℝ) :
    a 0 * g 0 + (∑' i, a (i+1) * (r^(i+1) * g (i+1))) = readAt r a g := by
  simpa [readAt] using (ha.readings r g).sum_add_tsum_nat_add 1

theorem norm2_succ (ha : Ends a) :
    (a 0)^2 + (∑' i, (a (i+1))^2) = norm2 a := by
  simpa [norm2] using ha.squares.sum_add_tsum_nat_add 1

theorem forecast (ha : Ends a) (hr : 0 ≤ r) (hu : r ≤ 1)
    (zero : readAt r a g = 0) (h : ∀ i < n, |g (i+1)| ≤ e)
    (b : ∀ i ≥ n, |g (i+1)| ≤ m) :
    (a 0 * g 0)^2 * (1-r^2) ≤
      (norm2 a - (a 0)^2) * ((r*e)^2 + (r^(n+1)*m)^2) := by
  obtain ⟨N,hN⟩ := ha
  have ends' : Ends a := ⟨N,hN⟩
  have cut (i : ℕ) (hi : i ∉ range (n+N)) : a (i+1) = 0 := by
    have t := mt mem_range.mpr hi
    exact hN _ (by omega)
  have eq := readAt_succ ends' r g
  rw [zero, tsum_eq_sum (s := range (n+N)) (fun i hi ↦ by rw [cut i hi, zero_mul])] at eq
  have cut2 := norm2_succ ends'
  rw [tsum_eq_sum (s := range (n+N)) (fun i hi ↦ by rw [cut i hi]; norm_num)] at cut2
  rw [eq_neg_of_add_eq_zero_left eq, neg_sq, ← cut2, add_sub_cancel_left]
  apply le_trans (mul_le_mul_of_nonneg_right (sum_mul_sq_le_sq_mul_sq (range (n+N))
    (fun i ↦ a (i+1)) (fun i ↦ r^(i+1) * g (i+1))) (sub_nonneg.mpr (pow_le_one₀ hr hu)))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (samples hr hu h b N) (sum_nonneg fun _ _ ↦ sq_nonneg _)

#print axioms forecast

end Cerny177.Waves
