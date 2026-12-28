/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Finite right shifts, discounted readings and squared norms
-/

@[expose] public section

noncomputable section

namespace Cerny177.Waves

open Finset
open scoped Classical

variable {a b : ℕ → ℝ} {r x y : ℝ} {d j n k N : ℕ} {P : Finset ℕ}

/-- All series in this module have finite support. -/
def Ends (a : ℕ → ℝ) := ∃ N : ℕ, ∀ i ≥ N, a i = 0

def push (d : ℕ) (a : ℕ → ℝ) (i : ℕ) : ℝ := if d ≤ i then a (i-d) else 0

def norm2 (a : ℕ → ℝ) := ∑' i, (a i)^2

def readAt (r : ℝ) (a g : ℕ → ℝ) := ∑' i, a i * (r^i * g i)

theorem Ends.sums (ha : Ends a) {f : ℕ → ℝ} (h : ∀ i, a i = 0 → f i = 0) :
    Summable f := by
  obtain ⟨N, hN⟩ := ha
  exact summable_of_ne_finset_zero (s := range N)
    fun i hi ↦ h i (hN i (le_of_not_gt (mt mem_range.mpr hi)))

theorem Ends.pushed (ha : Ends a) (d : ℕ) : Ends (push d a) := by
  obtain ⟨N, hN⟩ := ha
  refine ⟨N + d, fun i hi ↦ ?_⟩
  rw [push, ite_eq_left (by omega)]
  exact hN _ (by omega)

theorem Ends.both (ha : Ends a) (hb : Ends b) {f : ℕ → ℝ}
    (h : ∀ i, a i = 0 → b i = 0 → f i = 0) : Ends f := by
  obtain ⟨N, hN⟩ := ha
  obtain ⟨M, hM⟩ := hb
  exact ⟨N+M, fun i hi ↦ h i (hN i (by omega)) (hM i (by omega))⟩

theorem Ends.squares (ha : Ends a) : Summable (fun i ↦ (a i)^2) :=
  ha.sums fun i h ↦ by simp [h]

theorem Ends.readings (ha : Ends a) (r : ℝ) (g : ℕ → ℝ) :
    Summable (fun i ↦ a i * (r^i * g i)) :=
  ha.sums fun i h ↦ by simp [h]

theorem norm2_nonneg (a : ℕ → ℝ) : 0 ≤ norm2 a :=
  tsum_nonneg fun _ ↦ sq_nonneg _

theorem push_zero (a : ℕ → ℝ) : push 0 a = a := by
  ext i
  simp [push]

theorem push_push (d j : ℕ) (a : ℕ → ℝ) : push d (push j a) = push (j+d) a := by
  ext i
  simp only [push]
  split
  · split
    · rw [ite_eq_left (by omega), Nat.sub_sub, Nat.add_comm d j]
    · rw [ite_eq_right (by omega)]
  · rw [ite_eq_right (by omega)]

theorem pushed_sum (d : ℕ) (ha : Ends a) : ∑' i, push d a i = ∑' i, a i := by
  have h : Summable (push d a) := (ha.pushed d).sums fun _ hz ↦ hz
  rw [← h.sum_add_tsum_nat_add d, sum_eq_zero]
  · simp [push]
  · intro i hi
    exact ite_eq_right (not_le_of_gt (mem_range.mp hi))

theorem norm2_push (d : ℕ) (ha : Ends a) : norm2 (push d a) = norm2 a := by
  have h : Ends (fun i ↦ (a i)^2) :=
    ha.both ha fun i hi _ ↦ by simp [hi]
  unfold norm2
  rw [← pushed_sum d h]
  apply tsum_congr
  intro i
  simp only [push]
  split <;> simp

theorem readAt_push (d : ℕ) (r : ℝ) (ha : Ends a) (g : ℕ → ℝ) :
    readAt r (push d a) g = r^d * readAt r a (fun i ↦ g (d+i)) := by
  let f (i : ℕ) := a i * (r^i * g (d+i))
  have h : Ends f := ha.both ha fun i hi _ ↦ by simp [f,hi]
  change _ = r^d * ∑' i, f i
  rw [← pushed_sum d h, ← tsum_mul_left]
  apply tsum_congr
  intro i
  simp only [push, f]
  split
  · rename_i hi
    rw [Nat.add_sub_of_le hi]
    have e : r^i = r^d * r^(i-d) := by rw [← pow_add, Nat.add_sub_of_le hi]
    rw [e]
    ring
  · simp

theorem readAt_lin (ha : Ends a) (hb : Ends b) (x y r : ℝ) (g : ℕ → ℝ) :
    readAt r (fun i ↦ x*a i + y*b i) g = x * readAt r a g + y * readAt r b g := by
  unfold readAt
  simp only [add_mul, mul_assoc x, mul_assoc y]
  rw [Summable.tsum_add ((ha.readings r g).mul_left x) ((hb.readings r g).mul_left y),
    tsum_mul_left, tsum_mul_left]

#print axioms norm2_push
#print axioms readAt_push

end Cerny177.Waves
