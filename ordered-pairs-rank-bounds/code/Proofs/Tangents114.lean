/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Plan114

/-!
# Two rational tangents in the range below half the image
-/

@[expose] public section

noncomputable section

namespace Cerny114

/-- The positive parts of the first tangent and the increase to the second. -/
def rebate (r x : ℚ) : ℚ :=
  r*(max (134*x-62*r) 0/72 + 11*max (88*x-43*r) 0/360)

private theorem rebate_use {r x u z : ℚ} (rx : z = r-2*x) (h : 0 ≤ z)
    (h0 : u ≤ 0) (h1 : u ≤ -r*(5*r-67*z)/72) (h2 : u ≤ -r*(4*r-91*z)/40) :
    u ≤ -rebate r x := by
  unfold rebate
  rcases le_total (134*x-62*r) 0 with a|a
  · rw [max_eq_right a,max_eq_right (show 88*x-43*r ≤ 0 by linarith)]
    linarith
  rw [max_eq_left a]
  rcases le_total (88*x-43*r) 0 with l|l
  · rw [max_eq_right l]
    rw [rx] at h1
    linarith
  rw [max_eq_left l]
  rw [rx] at h2
  linarith

private theorem tangents {r x u : ℚ} (small : 2*x ≤ r) (xr : 0 ≤ r)
    (h0 : u ≤ 0)
    (disc : ∀ d : ℚ, 0 ≤ d → (r-2*x)*(r-x) ≤ 2*d*d → u ≤ -(r-x)^2/2 + r*d) :
    u ≤ -rebate r x := by
  have h : 0 ≤ r-2*x := by linarith
  apply rebate_use (z:=r-2*x) rfl h h0
  · have a := disc ((85*(r-2*x)+4*r)/72) (by positivity)
      (by linarith [sq_nonneg (77*(r-2*x)-4*r)])
    linarith [sq_nonneg (r-2*x)]
  have b := disc ((101*(r-2*x)+r)/40) (by positivity)
    (by linarith [sq_nonneg (99*(r-2*x)-r)])
  linarith [sq_nonneg (r-2*x)]

variable {n r k a b u m j t : ℕ} {D : ℚ} {f : ℕ → ℚ}

theorem Plan.small (P : Plan n r k D f) (bp : 0 < b) (low : 2*b ≤ r) :
    step f b ≤ ((n:ℚ)-b)^2/2 - rebate r b + D := by
  have br : b ≤ r := by omega
  have h : (2:ℚ)*b ≤ r := by exact_mod_cast low
  have simple := P.standard b bp br
  have bnd : step f b - ((n:ℚ)-b)^2/2 - D ≤ -rebate r b := by
    apply tangents h (by positivity) (by linarith)
    intro d pos test
    have a := P.discount b bp br d pos (by
      rw [Nat.cast_sub low,Nat.cast_mul,Nat.cast_ofNat]
      exact test)
    linarith
  linarith

theorem Plan.linear (P : Plan n r k D f) (bp : 0 < b) (le : b ≤ r) (hi : r ≤ 2*b) :
    step f b ≤ ((n:ℚ)-r)*(n+r-2*b)/2 + D := by
  have d := P.discount b bp le 0 le_rfl (by simp [Nat.sub_eq_zero_of_le hi])
  linarith

#print axioms Plan.small

end Cerny114
