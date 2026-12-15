/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Rational accounting for actual gaps at every attainable threshold
-/

@[expose] public section

noncomputable section

namespace Cerny114

/-- Cost of passing from b states to at most b−1, truncated at the target. -/
def step (f : ℕ → ℚ) (b : ℕ) : ℚ := f (b-1) - f b

/-- A single family of prices. In the discount, x can be any rational
upper estimate for the normalized cut term (in units of one state).
The gate is at an integer deficiency a. -/
structure Plan (n r k : ℕ) (D : ℚ) (f : ℕ → ℚ) : Prop where
  size : 0 < n
  sub : r ≤ n
  base : f r ≤ D
  loose : (n:ℚ) ≤ D
  band : (k:ℚ)*n ≤ D
  standard : ∀ b, 0 < b → b ≤ r → step f b ≤ ((n:ℚ)-b)^2/2 + D
  discount : ∀ b, 0 < b → b ≤ r → ∀ x : ℚ, 0 ≤ x →
    (↑(r-2*b : ℕ):ℚ)*(r-b : ℚ) ≤ 2*x*x →
      step f b ≤ ((n:ℚ)-b)^2/2 - ((r:ℚ)-b)^2/2 + r*x + D
  cap : ∀ b, 0 < b → b ≤ r → r+2*k ≤ 2*b → step f b ≤ ((n:ℚ)-r)^2 + D
  gate : ∀ a, n-r ≤ a → 2*a ≤ n → ∃ t : ℕ, n-r+t ≤ a ∧
    f (r-t) ≤ (n:ℚ)^2 + D ∧
    ∀ b, n-a < b → b ≤ r-t → step f b ≤ 2*(a:ℚ)*t + D

variable {n r k a b u m j t : ℕ} {D : ℚ} {f : ℕ → ℚ}

theorem Plan.nonneg (P : Plan n r k D f) : 0 ≤ D :=
  (Nat.cast_nonneg n).trans P.loose

theorem Plan.order (P : Plan n r k D f) : (r:ℚ) ≤ n := by exact_mod_cast P.sub

/-- Telescope with the right endpoint of each unit interval. -/
theorem telescope (le : m ≤ u) (g : ℕ → ℚ)
    (h : ∀ b, m < b → b ≤ u → step f b ≤ g b - g (b-1)) :
    f m ≤ f u + g u - g m := by
  induction u, le using Nat.le_induction with
  | base => linarith
  | succ u le ih =>
    have e := h (u+1) (by omega) le_rfl
    have l := ih (fun i a b ↦ h i a (by omega))
    simp only [step,Nat.add_sub_cancel] at e
    linarith

theorem telescope_const (le : m ≤ u) (c : ℚ)
    (h : ∀ b, m < b → b ≤ u → step f b ≤ c) :
    f m ≤ f u + ((u:ℚ)-m)*c := by
  have a : f m ≤ f u + u*c - m*c := by
    apply telescope le (fun x ↦ (x:ℚ)*c)
    intro b l r
    have e := h b l r
    rw [Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_one]
    linarith
  linarith

end Cerny114
