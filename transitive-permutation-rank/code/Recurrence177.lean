/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Shift177
public import Mathlib.Tactic.LinearCombination

/-!
# A finite causal filter and its exact energy estimate
-/

@[expose] public section

noncomputable section

namespace Cerny177.Waves

open Finset
open scoped Classical

variable {a b : ℕ → ℝ} {r x y : ℝ} {d j n k N : ℕ} {P : Finset ℕ}

/-- A truncated geometric series in the delay operator. -/
def pulse (d : ℕ) (x : ℝ) (a : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ ↦ 0
  | k+1 => fun i ↦ a i + x * push d (pulse d x a k) i

theorem Ends.pulse_ends (ha : Ends a) (d : ℕ) (x : ℝ) (k : ℕ) : Ends (pulse d x a k) := by
  induction k with
  | zero => exact ⟨0, fun _ _ ↦ rfl⟩
  | succ k ih =>
    exact ha.both (ih.pushed d) fun i h h' ↦ by simp [pulse,h,h']

theorem pulse_at_zero (hd : 0 < d) (hk : 0 < k) (x : ℝ) (a : ℕ → ℝ) :
    pulse d x a k 0 = a 0 := by
  cases k
  · omega
  · simp [pulse, push, hd.ne']

theorem pulse_formula (d k : ℕ) (x : ℝ) (a : ℕ → ℝ) (i : ℕ) :
    pulse d x a k i - x * push d (pulse d x a k) i =
      a i - x^k * push (k*d) a i := by
  induction k generalizing i with
  | zero => simp [pulse, push]
  | succ k ih =>
    rw [Nat.succ_mul, ← push_push, pow_succ, pulse]
    by_cases hi : d ≤ i
    · simp only [push, ite_eq_left hi]
      specialize ih (i-d)
      simp only [push] at ih
      linear_combination x * ih
    · simp [push,hi]

theorem energy_swap (ha : Ends a) (d : ℕ) (x : ℝ) :
    norm2 (fun i ↦ x*a i - push d a i) = norm2 (fun i ↦ a i - x*push d a i) := by
  let b := push d a
  let c (i : ℕ) := a i - x*b i
  have hb : Ends b := ha.pushed d
  have hc : Ends c := ha.both hb fun i h h' ↦ by simp [c,h,h']
  have E : ∀ i, (x*a i-b i)^2 = (c i)^2 + (x^2-1)*((a i)^2-(b i)^2) := by
    intro i
    unfold c
    ring
  change ∑' i, (x*a i-b i)^2 = ∑' i, (c i)^2
  simp only [E]
  rw [hc.squares.tsum_add ((ha.squares.sub hb.squares).mul_left _), tsum_mul_left,
    ha.squares.tsum_sub hb.squares]
  change _ + _ * (norm2 a - norm2 (push d a)) = _
  rw [norm2_push d ha, sub_self, mul_zero, add_zero]

theorem energy_loss (ha : Ends a) (d : ℕ) (hx : 0 ≤ x) :
    norm2 (fun i ↦ a i - x*push d a i) ≤ (1+x)^2 * norm2 a := by
  let b := push d a
  let c (i : ℕ) := a i - x*b i
  have hb : Ends b := ha.pushed d
  have hc : Ends c := ha.both hb fun i h h' ↦ by simp [c,h,h']
  have E (i : ℕ) : (c i)^2 ≤ (1+x)*((a i)^2+x*(b i)^2) := by
    unfold c
    nlinarith only [mul_nonneg hx (sq_nonneg (a i+b i))]
  apply le_trans (hc.squares.tsum_le_tsum E
    ((ha.squares.add (hb.squares.mul_left x)).mul_left _))
  rw [tsum_mul_left, ha.squares.tsum_add (hb.squares.mul_left x), tsum_mul_left]
  change _ * (norm2 a + x * norm2 (push d a)) ≤ _
  rw [norm2_push d ha]
  exact le_of_eq (by ring)

/-- The new vector corresponds to multiplying the coefficient polynomial by
(1 − z^d) times a finite geometric sum, with the discounts accounted for. -/
def notch (d k : ℕ) (r : ℝ) (a : ℕ → ℝ) (i : ℕ) :=
  r^d * pulse d (r^d) a k i - push d (pulse d (r^d) a k) i

theorem Ends.notched (ha : Ends a) (d k : ℕ) (r : ℝ) : Ends (notch d k r a) := by
  have h := ha.pulse_ends d (r^d) k
  exact h.both (h.pushed d) fun i u v ↦ by simp [notch,u,v]

theorem notch_at_zero (hd : 0 < d) (hk : 0 < k) (r : ℝ) (a : ℕ → ℝ) :
    notch d k r a 0 = r^d * a 0 := by
  simp [notch, pulse_at_zero hd hk, push, hd.ne']

theorem notch_energy (ha : Ends a) (d k : ℕ) (hr : 0 ≤ r) :
    norm2 (notch d k r a) ≤ (1 + r^(d*k))^2 * norm2 a := by
  unfold notch
  rw [energy_swap (ha.pulse_ends _ _ _) d, pow_mul]
  simp only [pulse_formula]
  exact energy_loss ha (k*d) (pow_nonneg (pow_nonneg hr _) _)

#print axioms notch_energy

end Cerny177.Waves
