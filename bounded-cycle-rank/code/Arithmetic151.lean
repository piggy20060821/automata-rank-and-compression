/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Mathlib.Algebra.GCDMonoid.Basic
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# A short simultaneous return among three candidate pairs
-/

@[expose] public section

noncomputable section

namespace Cerny151


theorem product_gcd {p a b c : ℕ} (h : p ∣ a*b*c) :
    p ∣ p.gcd a * p.gcd b * p.gcd c := by
  have h₁ : p.gcd (a*b*c) ∣ p.gcd (a*b) * p.gcd c := gcd_mul_dvd_mul_gcd p (a*b) c
  have h₂ : p.gcd (a*b) ∣ p.gcd a * p.gcd b := gcd_mul_dvd_mul_gcd p a b
  rw [Nat.gcd_eq_left h] at h₁
  exact h₁.trans (mul_dvd_mul h₂ dvd_rfl)

theorem three_periods {p a b c n h : ℕ} (pp : 0 < p) (hp : p ≤ n)
    (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n)
    (div : p ∣ a*b*c) (lim : n^5 ≤ h^3) :
    p.lcm a ≤ h ∨ p.lcm b ≤ h ∨ p.lcm c ≤ h := by
  by_contra! far
  have npos := pp.trans_le hp
  have hpos : 0 < h := Nat.pos_of_ne_zero (fun e ↦ by
    rw [e] at lim; exact (not_lt.mpr lim) (by simp; positivity))
  have gp (x : ℕ) := Nat.gcd_pos_of_pos_left x pp
  have bound (x : ℕ) (hx : x ≤ n) (d : h < p.lcm x) : p.gcd x*h < p*n := by
    calc
      _ < p.gcd x * p.lcm x := Nat.mul_lt_mul_of_pos_left d (gp x)
      _ = p*x := Nat.gcd_mul_lcm .. 
      _ ≤ p*n := Nat.mul_le_mul_left _ hx
  have u := bound a ha far.1
  have v := bound b hb far.2.1
  have w := bound c hc far.2.2
  have gp₀ := gp a
  have gp₁ := gp b
  have gp₂ := gp c
  have l₁ : p.gcd a*h*(p.gcd b*h) < p*n*(p*n) :=
    Nat.mul_lt_mul_of_lt_of_le' u v.le (by positivity)
  have l₂ : p.gcd a*h*(p.gcd b*h)*(p.gcd c*h) < p*n*(p*n)*(p*n) :=
    Nat.mul_lt_mul_of_lt_of_le' l₁ w.le (by positivity)
  apply (not_lt.mpr (Nat.mul_le_mul_left p lim))
  calc
    p*h^3 ≤ p.gcd a * p.gcd b * p.gcd c * h^3 :=
      Nat.mul_le_mul_right _ (Nat.le_of_dvd (by positivity) (product_gcd div))
    _ = p.gcd a*h*(p.gcd b*h)*(p.gcd c*h) := by ring
    _ < p*n*(p*n)*(p*n) := l₂
    _ = p * (p^2*n^3) := by ring
    _ ≤ p * (n^2*n^3) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp _))
    _ = p * n^5 := by ring

#print axioms three_periods

end Cerny151
