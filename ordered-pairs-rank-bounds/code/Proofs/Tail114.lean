/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Tangents114

/-!
# The last ranks via finite differences of a piecewise cubic
-/

@[expose] public section

noncomputable section

namespace Cerny114

def saved (r x : ℚ) : ℚ :=
  r*((max (134*x-62*r) 0)^2/(2*134*72) + 11*(max (88*x-43*r) 0)^2/(2*88*360))

def lastPrice (n r x : ℚ) : ℚ :=
  (n^3 - (n-x)^3)/6 - saved r x

def bottom (n r : ℚ) : ℚ :=
  (n^3 - (n-r/2)^3)/6 - r^3/700

private theorem hinge (a b : ℚ) :
    (max a 0)^2 - (max b 0)^2 ≤ 2 * max a 0 * (a-b) := by
  rcases le_total a 0 with u|u
  · rw [max_eq_right u]
    linarith [sq_nonneg (max b 0)]
  rw [max_eq_left u]
  rcases le_total b 0 with v|v
  · rw [max_eq_right v]
    linarith [mul_nonpos_of_nonneg_of_nonpos u v,sq_nonneg a]
  rw [max_eq_left v]
  linarith [sq_nonneg (a-b)]

private theorem saved_diff {r : ℚ} (hr : 0 ≤ r) (x y : ℚ) :
    saved r y - saved r x ≤ (y-x)*rebate r y := by
  have h1 := mul_le_mul_of_nonneg_left (hinge (134*y-62*r) (134*x-62*r)) hr
  have h2 := mul_le_mul_of_nonneg_left (hinge (88*y-43*r) (88*x-43*r)) hr
  unfold saved rebate
  linarith only [h1,h2]

theorem last_diff {n r x y : ℚ} (hr : 0 ≤ r) (xy : x ≤ y) (yn : y ≤ n) :
    (y-x)*((n-y)^2/2 - rebate r y) ≤ lastPrice n r y - lastPrice n r x := by
  have a := mul_nonneg (sq_nonneg (y-x))
    (show 0 ≤ 3*(n-y)+(y-x) by linarith)
  unfold lastPrice
  linarith only [a,saved_diff hr x y]

theorem last_mono {n r x y : ℚ} (hr : 0 ≤ r) (rn : r ≤ n)
    (xy : x ≤ y) (yr : y ≤ r/2) : lastPrice n r x ≤ lastPrice n r y := by
  have a : max (134*y-62*r) 0 ≤ 5*r := max_le (by linarith) (by linarith)
  have b : max (88*y-43*r) 0 ≤ r := max_le (by linarith) hr
  have e : rebate r y ≤ r*(r/10) := by
    unfold rebate
    apply mul_le_mul_of_nonneg_left _ hr
    linarith
  have h : (r/2)^2 ≤ (n-y)^2 := (sq_le_sq₀ (by linarith) (by linarith)).mpr (by linarith)
  have lo : 0 ≤ (n-y)^2/2 - rebate r y := by linarith [sq_nonneg r]
  exact sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr xy) lo).trans (last_diff hr xy (by linarith)))

theorem saved_end {r : ℚ} (hr : 0 ≤ r) : saved r (r/2) = 63*r^3/42880 := by
  unfold saved
  rw [max_eq_left (by linarith : 0 ≤ 134*(r/2)-62*r),
    max_eq_left (by linarith : 0 ≤ 88*(r/2)-43*r)]
  ring

theorem last_end {n r : ℚ} (hr : 0 ≤ r) : lastPrice n r (r/2) ≤ bottom n r := by
  unfold lastPrice bottom
  rw [saved_end hr]
  linarith [show 0 ≤ r^3 by positivity]

theorem last_start (n : ℚ) {r : ℚ} (hr : 0 ≤ r) : lastPrice n r 0 = 0 := by
  unfold lastPrice saved
  rw [max_eq_right (by linarith : 134*0-62*r ≤ 0),max_eq_right (by linarith : 88*0-43*r ≤ 0)]
  ring

variable {n r k a b u m j t : ℕ} {D : ℚ} {f : ℕ → ℚ}

theorem half_le (r : ℕ) : (↑(r/2 : ℕ):ℚ) ≤ (r:ℚ)/2 := by
  have a : (↑(r/2 : ℕ):ℚ)*2 ≤ r := by exact_mod_cast (show (r/2)*2 ≤ r by omega)
  linarith

theorem half_ge (r : ℕ) : (r:ℚ)/2 ≤ (↑(r/2 : ℕ):ℚ)+1 := by
  have a : (r:ℚ) ≤ (↑(r/2 : ℕ):ℚ)*2+2 := by exact_mod_cast (show r ≤ (r/2)*2+2 by omega)
  linarith

theorem Plan.tail (P : Plan n r k D f) :
    f 0 ≤ f (r/2) + bottom n r + n*D := by
  have endCost := (last_mono (Nat.cast_nonneg (α:=ℚ) r) P.order (half_le r) le_rfl).trans
    (last_end (by positivity))
  let g : ℕ → ℚ := fun x ↦ lastPrice n r x + x*D
  have h : f 0 ≤ f (r/2) + g (r/2) - g 0 := by
    apply telescope (Nat.zero_le _) g
    intro b bp low
    have t := P.small bp (by omega)
    have small : (b:ℚ) ≤ n := by exact_mod_cast (show b ≤ n by have := P.sub; omega)
    have y := last_diff (Nat.cast_nonneg (α:=ℚ) r) (show (b:ℚ)-1 ≤ b by linarith) small
    unfold g
    rw [Nat.cast_sub bp,Nat.cast_one]
    linarith
  have c := mul_le_mul_of_nonneg_right
    (show (↑(r/2 : ℕ):ℚ) ≤ n by linarith [P.order,half_le r,Nat.cast_nonneg (α:=ℚ) r]) P.nonneg
  unfold g at h
  rw [Nat.cast_zero,last_start _ (by positivity)] at h
  linarith

#print axioms Plan.tail

end Cerny114
