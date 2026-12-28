/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Rotation191

/-!
# Uniform estimates for finite Markov averages

The starting column is nonnegative. Its excess over the threshold on the heavy
states vanishes there at every step. The entries of the kernel give a quantitative
drop in the stationary mean of this excess.
-/

@[expose] public section

noncomputable section

namespace Cerny192.Light

open Finset

variable {I : Type*} [Fintype I] {T : I → I → ℝ} {π x : I → ℝ}
    {γ b : ℝ} {H : Finset I} {m l N : ℕ}

/-- The action of a row-stochastic kernel on observables. -/
def step (T : I → I → ℝ) (x : I → ℝ) (i : I) := ∑ j, T i j * x j

/-- The stationary average of a column does not change after a step. -/
theorem average (stat : ∀ j, ∑ i, π i * T i j = π j) (y : I → ℝ) :
    ∑ i, π i * step T y i = ∑ i, π i * y i := by
  simp only [step, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, stat]

/-- Every stationary mass is at least the common entry bound. -/
theorem mass_lower (floorT : ∀ i j, γ ≤ T i j) (law : 0 ≤ π)
    (total : ∑ i, π i = 1) (stat : ∀ j, ∑ i, π i * T i j = π j)
    (j : I) : γ ≤ π j := by
  calc
    γ = (∑ i, π i) * γ := by rw [total, one_mul]
    _ ≤ ∑ i, π i * T i j := by
      rw [Finset.sum_mul]
      exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (floorT i j) (law i)
    _ = π j := stat j

/-- A sequence paying at least a fraction 1/m of its current value per step
is halved in m steps, with the degenerate case m = 0 included. -/
theorem half (E : ℕ → ℝ) (nonneg : ∀ k, 0 ≤ E k)
    (drop : ∀ k, E k ≤ (m : ℝ) * (E k - E (k + 1))) (t : ℕ) :
    2 * E (t + m) ≤ E t := by
  by_cases hm : m = 0
  · subst m
    have h := drop t
    simp only [Nat.cast_zero, zero_mul] at h
    simp only [Nat.add_zero]
    linarith
  have pm : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  have acc (k : ℕ) : (k : ℝ) * E (t+k) ≤ (m : ℝ) * (E t - E (t+k)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have d := drop (t+k)
      have a : E (t+k+1) ≤ E (t+k) :=
        sub_nonneg.mp (nonneg_of_mul_nonneg_right ((nonneg _).trans d) pm)
      rw [Nat.cast_succ, ← Nat.add_assoc]
      have w := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) k)
      linarith
  apply le_of_mul_le_mul_left _ pm
  linarith [acc m]

/-- Repeated halvings bound a small tail at any later time. -/
theorem repeated (E : ℕ → ℝ) (nonneg : ∀ k, 0 ≤ E k)
    (anti : Antitone E) (drop : ∀ k, E k ≤ (m : ℝ) * (E k - E (k + 1)))
    (time : m*l ≤ N) : (2:ℝ)^l * E N ≤ E 0 := by
  have bound (s : ℕ) : (2:ℝ)^s * E (m*s) ≤ E 0 := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ, Nat.mul_succ, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (half E nonneg drop (m*s)) (by positivity)).trans ih
  exact (mul_le_mul_of_nonneg_left (anti time) (by positivity : 0 ≤ (2:ℝ)^l)).trans (bound l)


/-- A single application of the stochastic operator preserves nonnegativity. -/
theorem nonnegative (ht : ∀ i j, 0 ≤ T i j) (hx : 0 ≤ x) : 0 ≤ step T x := by
  intro i
  exact sum_nonneg fun j _ ↦ mul_nonneg (ht i j) (hx j)

/-- Taking the nonnegative part after averaging never increases the excess. -/
theorem excess (rows : ∀ i, ∑ j, T i j = 1) (ht : ∀ i j, 0 ≤ T i j)
    (x : I → ℝ) (a : ℝ) (i : I) :
    max (step T x i - a) 0 ≤ step T (fun j ↦ max (x j - a) 0) i := by
  refine max_le ?_ (nonnegative ht (fun j ↦ le_max_right (x j - a) 0) i)
  calc
    _ = ∑ j, T i j * (x j - a) := by
      simp only [step, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, rows, one_mul]
    _ ≤ _ := sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (le_max_left _ 0) (ht i j)

variable [DecidableEq I]

/-- Losing the entire contribution on H consumes a definite amount of the
stationary mean of a nonnegative excess column. -/
theorem lost (floorT : ∀ i j, γ ≤ T i j) (law : 0 ≤ π)
    (stat : ∀ j, ∑ i, π i * T i j = π j)
    (mass : ∑ i ∈ Hᶜ, π i ≤ (m:ℝ)*γ*∑ i ∈ H, π i)
    {y : I → ℝ} (hx : 0 ≤ x) (hxH : ∀ i ∈ H, x i = 0)
    (hyH : ∀ i ∈ H, y i = 0) (step_le : y ≤ step T x) :
    (∑ i, π i * y i) ≤ (∑ i, π i * x i) ∧
    (∑ i, π i * x i) ≤ (m:ℝ) * ((∑ i, π i * x i) - ∑ i, π i * y i) := by
  have lower (i) : γ * (∑ j, x j) ≤ step T x i := by
    rw [Finset.mul_sum]
    exact sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (floorT i j) (hx j)
  have loss : (∑ i ∈ H, π i) * (γ * ∑ j, x j) ≤
      (∑ i, π i * x i) - ∑ i, π i * y i := by
    rw [← average stat x, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine le_trans ?_ (Finset.sum_le_univ_sum_of_nonneg (s := H)
      (f := fun i ↦ π i * step T x i - π i * y i)
      (fun i ↦ sub_nonneg.mpr (mul_le_mul_of_nonneg_left (step_le i) (law i))))
    refine sum_le_sum fun i hi ↦ ?_
    rw [hyH i hi, mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_left (lower i) (law i)
  refine ⟨?_, ?_⟩
  · rw [← average stat x]
    exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (step_le i) (law i)
  have null : ∑ i ∈ H, π i * x i = 0 :=
    sum_eq_zero fun i hi ↦ by rw [hxH i hi, mul_zero]
  calc
    _ = ∑ i ∈ Hᶜ, π i * x i := by
      rw [← sum_add_sum_compl H (fun i ↦ π i * x i), null, zero_add]
    _ ≤ (∑ i ∈ Hᶜ, π i) * ∑ j, x j := by
      rw [Finset.sum_mul]
      exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (single_le_sum (f := x) (fun j _ ↦ hx j) (mem_univ i)) (law i)
    _ ≤ ((m:ℝ)*γ*∑ i ∈ H, π i) * ∑ j, x j :=
      mul_le_mul_of_nonneg_right mass (sum_nonneg fun j _ ↦ hx j)
    _ = (m:ℝ) * ((∑ i ∈ H, π i) * (γ * ∑ j, x j)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left loss (Nat.cast_nonneg _)


/-- Uniform domination of the N-step rows by (b+1) times the stationary law.
Every state in H has stationary weight at least 1/b, and the remaining total
weight is at most m times the one-step lower bound times the weight of H. -/
theorem bound (rows : ∀ i, ∑ j, T i j = 1) (floorT : ∀ i j, γ ≤ T i j)
    (pos : 0 < γ) (law : 0 ≤ π) (total : ∑ i, π i = 1)
    (stat : ∀ j, ∑ i, π i * T i j = π j)
    (pb : 0 ≤ b) (high : ∀ i ∈ H, 1 ≤ b * π i)
    (mass : ∑ i ∈ Hᶜ, π i ≤ (m:ℝ)*γ*∑ i ∈ H, π i)
    (rounds : 1 ≤ (2:ℝ)^l*γ) (time : m*l ≤ N) (hx : 0 ≤ x) (i : I) :
    (step T)^[N] x i ≤ (b+1)*(∑ j, π j * x j) := by
  let φ := ∑ j, π j * x j
  have pφ : 0 ≤ φ := sum_nonneg fun j _ ↦ mul_nonneg (law j) (hx j)
  let z (k : ℕ) := (step T)^[k] x
  have ht (i j : I) : 0 ≤ T i j := pos.le.trans (floorT i j)
  have next (k : ℕ) : z (k+1) = step T (z k) := Function.iterate_succ_apply' (step T) k x
  have nz (k : ℕ) : 0 ≤ z k := by
    induction k with
    | zero => exact hx
    | succ k ih => rw [next]; exact nonnegative ht ih
  have const (k : ℕ) : ∑ j, π j * z k j = φ := by
    induction k with
    | zero => rfl
    | succ k ih => rw [next, average stat]; exact ih
  let e (k : ℕ) (j : I) := max (z k j - b * φ) 0
  have ne (k : ℕ) : 0 ≤ e k := fun _ ↦ le_max_right _ _
  have vanish (k : ℕ) (j) (hj : j ∈ H) : e k j = 0 := by
    have a : π j * z k j ≤ φ := by
      rw [← const k]
      exact single_le_sum (f := fun l ↦ π l * z k l)
        (fun l _ ↦ mul_nonneg (law l) (nz k l)) (mem_univ j)
    have below : z k j ≤ b * φ := calc
      _ = 1 * z k j := (one_mul _).symm
      _ ≤ (b * π j) * z k j := mul_le_mul_of_nonneg_right (high j hj) (nz k j)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left a pb
    exact max_eq_right (sub_nonpos.mpr below)
  let E (k : ℕ) := ∑ j, π j * e k j
  have nE (k : ℕ) : 0 ≤ E k := sum_nonneg fun j _ ↦ mul_nonneg (law j) (ne k j)
  have updates (k : ℕ) : E (k+1) ≤ E k ∧ E k ≤ (m:ℝ) * (E k - E (k+1)) := by
    refine lost floorT law stat mass (ne k) (vanish k) (vanish (k+1)) ?_
    intro j
    dsimp only [e]
    rw [next]
    exact excess rows ht _ _ _
  have early : E 0 ≤ φ := by
    refine sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (law j)
    exact max_le (sub_le_self _ (mul_nonneg pb pφ)) (hx j)
  have tail : E N ≤ γ * φ := by
    have a := repeated E nE (antitone_nat_of_succ_le (fun k ↦ (updates k).1))
      (fun k ↦ (updates k).2) time
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^l)
    refine a.trans (early.trans ?_)
    rw [← mul_assoc]
    exact le_mul_of_one_le_left pφ rounds
  have small : e N i ≤ φ := by
    apply le_of_mul_le_mul_left _ pos
    calc
      _ ≤ π i * e N i :=
          mul_le_mul_of_nonneg_right (mass_lower floorT law total stat i) (ne N i)
      _ ≤ E N := single_le_sum (f := fun j ↦ π j * e N j)
          (fun j _ ↦ mul_nonneg (law j) (ne N j)) (mem_univ i)
      _ ≤ _ := tail
  have low : z N i - b * φ ≤ φ := (le_max_left _ 0).trans small
  change z N i ≤ (b+1) * φ
  linarith

end Cerny192.Light

