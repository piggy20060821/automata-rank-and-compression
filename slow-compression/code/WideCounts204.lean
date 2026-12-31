/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Mathlib.Data.Nat.Choose.Basic

/-!
# Arithmetic for the first two Macaulay raising formulas

We give the numerical splitting and averaging steps directly, without an
external growth theorem. Here q is the size of a support minus the mark size.
-/

@[expose] public section

namespace Cerny204.Wide

/-- Number of supports allowed by a one-point list of length t. -/
def pointCap (q t : ℕ) := (q + t).choose (q + 1)

/-- Number of supports allowed by a pair list of length a.choose 2 + b, b < a. -/
def pairCap (q a b : ℕ) := (q + a).choose (q + 2) + pointCap q b

variable {q t a b x y n m r A B : ℕ}

@[simp] theorem pointCap_zero (q : ℕ) : pointCap q 0 = 0 :=
  Nat.choose_eq_zero_of_lt (by omega)

theorem pointCap_mono (q : ℕ) (le : x ≤ y) : pointCap q x ≤ pointCap q y :=
  Nat.choose_le_choose _ (by omega)

theorem pairCap_mono (q : ℕ) (lo : x ≤ a) (hi : y ≤ b) :
    pairCap q x y ≤ pairCap q a b :=
  Nat.add_le_add (Nat.choose_le_choose _ (by omega)) (pointCap_mono q hi)

theorem pointCap_succ (q x : ℕ) :
    pointCap q (x + 1) = (q + x).choose q + pointCap q x := by
  unfold pointCap
  rw [← Nat.add_assoc, Nat.choose_succ_succ']

theorem pairCap_succ (q a b : ℕ) :
    pairCap q (a + 1) b = pointCap q a + pairCap q a b := by
  unfold pairCap pointCap
  rw [← Nat.add_assoc, Nat.choose_succ_succ' (q + a) (q + 1), Nat.add_assoc]

theorem choose_pair_succ (a : ℕ) : (a + 1).choose 2 = a + a.choose 2 := by
  rw [Nat.choose_succ_succ' a 1, Nat.choose_one_right]

theorem split_pairs (s : ℕ) : ∃ a b : ℕ, b < a ∧ s = a.choose 2 + b := by
  induction s with
  | zero => exact ⟨1, 0, by decide, by decide⟩
  | succ s ih =>
    obtain ⟨a, b, h, hs⟩ := ih
    by_cases step : b + 1 < a
    · exact ⟨a, b + 1, step, by omega⟩
    · exact ⟨a + 1, 0, by omega, by rw [choose_pair_succ]; omega⟩

/-- Transferring a fixed amount to the larger summand cannot decrease the sum. -/
theorem pointCap_shift (q t : ℕ) (le : x ≤ y) :
    pointCap q (x + t) + pointCap q y ≤ pointCap q x + pointCap q (y + t) := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc y, pointCap_succ, pointCap_succ q (y + t)]
    have := Nat.choose_le_choose (a := q + (x + t)) (b := q + (y + t)) q (by omega)
    omega

/-- At a link of length t below a, the remaining capacity has a valid
two-term expansion whose loss pays the point bound on the link. -/
theorem pairCap_split (q : ℕ) (ha : 2 ≤ a) (hb : b < a) (ht : t < a) :
    ∃ x y : ℕ, y < x ∧ a.choose 2 + b = x.choose 2 + y + t ∧
      pairCap q x y + pointCap q t ≤ pairCap q a b := by
  by_cases lo : t ≤ b
  · refine ⟨a, b - t, by omega, by omega, ?_⟩
    have cmp := pointCap_shift q t (Nat.zero_le (b - t))
    rw [Nat.zero_add, pointCap_zero, Nat.sub_add_cancel lo] at cmp
    unfold pairCap
    omega
  · let x := a - 1
    have step : x + 1 = a := by unfold x; omega
    let y := x - t + b
    have small : y < x := by unfold y; omega
    have le : b ≤ y := by unfold y; omega
    refine ⟨x, y, small, ?_, ?_⟩
    · have hp := choose_pair_succ x
      rw [step] at hp
      unfold y
      omega
    · have cmp := pointCap_shift q (t - b) le
      rw [show b + (t - b) = t by omega,
        show y + (t - b) = x by unfold y; omega] at cmp
      have hp := pairCap_succ q x b
      rw [step] at hp
      rw [hp]
      unfold pairCap
      omega

/-- In the other case, removing at least a marks lowers both upper indices. -/
theorem pair_delete (ha : 2 ≤ a) (large : a ≤ t)
    (bound : x + t ≤ a.choose 2 + b) :
    x ≤ (a - 1).choose 2 + (b - 1) := by
  have hp := choose_pair_succ (a - 1)
  rw [Nat.sub_add_cancel (show 1 ≤ a by omega)] at hp
  omega

theorem mean_grow (height : m ≤ r) (more : r ≤ n) (mono : A ≤ B)
    (base : A * r ≤ B * (r - m)) : A * n ≤ B * (n - m) := by
  have lift := Nat.add_le_add base (Nat.mul_le_mul_right (n - r) mono)
  rwa [← Nat.mul_add, ← Nat.mul_add, show r + (n - r) = n by omega,
    show r - m + (n - r) = n - m by omega] at lift

theorem pointCap_mean (q : ℕ) (ht : 1 ≤ t) (large : q + t ≤ n) :
    pointCap q (t - 1) * n ≤ pointCap q t * (n - (q + 1)) := by
  apply mean_grow (r := q + t) (by omega) large (pointCap_mono _ (Nat.sub_le ..))
  have e := Nat.choose_mul_succ_eq (q + (t - 1)) (q + 1)
  rw [show q + (t - 1) + 1 = q + t by omega] at e
  exact e.le

theorem pointCap_extra (q : ℕ) (hb : b < a) :
    pointCap q (b - 1) * (q + a + 1) ≤ pointCap q b * (a - 1) + pointCap q (a - 1) := by
  by_cases zero : b = 0
  · simp [zero]
  have e := Nat.choose_mul_succ_eq (q + (b - 1)) (q + 1)
  rw [show q + (b - 1) + 1 = q + b by omega, show q + b - (q + 1) = b - 1 by omega] at e
  change pointCap q (b - 1) * (q + b) = pointCap q b * (b - 1) at e
  calc
    _ = pointCap q (b - 1) * (q + b) + pointCap q (b - 1) * (a - b) +
          pointCap q (b - 1) := by
      rw [← Nat.mul_add, show q + b + (a - b) = q + a by omega, Nat.mul_succ]
    _ ≤ pointCap q b * (b - 1) + pointCap q b * (a - b) + pointCap q (a - 1) := by
      rw [e]
      exact Nat.add_le_add (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (pointCap_mono _ (by omega))) _) (pointCap_mono _ (by omega))
    _ = _ := by rw [← Nat.mul_add, show b - 1 + (a - b) = a - 1 by omega]

theorem pairCap_mean (q : ℕ) (ha : 2 ≤ a) (hb : b < a) (large : q + a + 1 ≤ n) :
    pairCap q (a - 1) (b - 1) * n ≤ pairCap q a b * (n - (q + 2)) := by
  apply mean_grow (r := q + a + 1) (by omega) large (pairCap_mono q (Nat.sub_le ..)
    (Nat.sub_le ..))
  rw [show q + a + 1 - (q + 2) = a - 1 by omega]
  have e := Nat.choose_mul_succ_eq (q + (a - 1)) (q + 2)
  rw [show q + (a - 1) + 1 = q + a by omega, show q + a - (q + 2) = a - 2 by omega] at e
  have step := Nat.choose_succ_succ' (q + (a - 1)) (q + 1)
  rw [show q + (a - 1) + 1 = q + a by omega] at step
  change (q + a).choose (q + 2) = pointCap q (a - 1) +
    (q + (a - 1)).choose (q + 2) at step
  have endpiece : (q + a).choose (q + 2) * (a - 1) =
      (q + a).choose (q + 2) * (a - 2) + (q + a).choose (q + 2) := by
    rw [show a - 1 = a - 2 + 1 by omega, Nat.mul_succ]
  have extra := pointCap_extra q hb
  unfold pairCap
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_succ ((q + (a - 1)).choose (q + 2))]
  omega

end Cerny204.Wide
