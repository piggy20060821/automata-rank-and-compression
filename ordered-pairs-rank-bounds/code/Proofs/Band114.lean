/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Tail114

/-!
# Two prices above half rank and a bounded exceptional band
-/

@[expose] public section

noncomputable section

namespace Cerny114

variable {n r k a b u m j t : ℕ} {D : ℚ} {f : ℕ → ℚ}

theorem Plan.square (P : Plan n r k D f) (bp : 0 < b) (br : b ≤ r) :
    step f b ≤ (n:ℚ)^2 + D := by
  have bn := Nat.cast_le (α:=ℚ) |>.mpr (br.trans P.sub)
  have z : ((n:ℚ)-b)^2 ≤ (n:ℚ)^2 := (sq_le_sq₀ (by linarith)
    (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℚ) b])
  linarith [P.standard b bp br,sq_nonneg (n:ℚ)]

/-- The k possibly expensive steps immediately beyond half the image
are absorbed in the common error. The argument applies to any interval. -/
theorem Plan.window (P : Plan n r k D f) (mlo : r/2 ≤ m) (le : m ≤ u) (ur : u ≤ r)
    {cost : ℚ} (non : 0 ≤ cost)
    (price : ∀ b, m < b → b ≤ u → r+2*k ≤ 2*b → step f b ≤ cost + D) :
    f m ≤ f u + ((u:ℚ)-m)*cost + 2*n*D := by
  let s := min u (m+k)
  have l : m ≤ s := by unfold s; omega
  have t : s ≤ u := min_le_left ..
  have a := telescope_const l ((n:ℚ)^2+D) (f:=f)
    (fun b h g ↦ P.square (by omega) (by omega))
  have z : f s ≤ f u + ((u:ℚ)-s)*(cost+D) := by
    apply telescope_const t
    intro b bs bu
    unfold s at bs
    exact price b (by omega) bu (by omega)
  have e := mul_le_mul_of_nonneg_left P.band (Nat.cast_nonneg (α:=ℚ) n)
  have small := mul_le_mul_of_nonneg_right
    (show (s:ℚ) ≤ m+k by exact_mod_cast (min_le_right u (m+k))) (sq_nonneg (n:ℚ))
  have gp := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℚ) |>.mpr l) non
  have all := mul_le_mul_of_nonneg_right
    (show (u:ℚ) ≤ n by exact_mod_cast (ur.trans P.sub)) P.nonneg
  linarith only [a,z,small,e,gp,all,mul_nonneg (Nat.cast_nonneg (α:=ℚ) m) P.nonneg]

theorem Plan.window_cap (P : Plan n r k D f) (mlo : r/2 ≤ m) (le : m ≤ u) (ur : u ≤ r) :
    f m ≤ f u + ((u:ℚ)-m)*((n:ℚ)-r)^2 + 2*n*D :=
  P.window mlo le ur (sq_nonneg _) (fun b h g ↦ P.cap b (by omega) (by omega))

theorem Plan.nsq (P : Plan n r k D f) : (n:ℚ)^2 ≤ n*D := by
  rw [sq]
  exact mul_le_mul_of_nonneg_left P.loose (by positivity)

theorem Plan.d_le (P : Plan n r k D f) : D ≤ n*D := by
  have t : (1:ℚ) ≤ n := by exact_mod_cast P.size
  simpa only [one_mul] using mul_le_mul_of_nonneg_right t P.nonneg

theorem Plan.mid_cap (P : Plan n r k D f) (large : n ≤ 2*r) :
    f (r/2) ≤ f (n/2) + ((n:ℚ)-r)^3/2 + 3*n*D := by
  have sub := P.sub
  have z := P.window_cap le_rfl (show r/2 ≤ n/2 by omega) (by omega)
  have l : ((n:ℚ)-r)^2 ≤ (n:ℚ)^2 := (sq_le_sq₀ (sub_nonneg.mpr P.order)
    (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℚ) r])
  have gap : (↑(n/2 : ℕ):ℚ)-↑(r/2 : ℕ) ≤ ((n:ℚ)-r)/2+1 := by
    linarith [half_le n,half_ge r]
  have u := mul_le_mul_of_nonneg_right gap (sq_nonneg ((n:ℚ)-r))
  linarith only [z,l,u,P.nsq]

def arc (n r x : ℚ) : ℚ := (n-r)*((n+r)*x-x^2)/2

private theorem arc_mono {n r x y : ℚ} (rn : r ≤ n) (le : x ≤ y) (top : y ≤ r) :
    arc n r x ≤ arc n r y := by
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr rn) (sub_nonneg.mpr le))
    (show 0 ≤ n+r-y-x by linarith)
  unfold arc
  linarith

private theorem arc_round {n r x y : ℚ} (rr : 0 ≤ r) (rn : r ≤ n)
    (xx : 0 ≤ x) (le : x ≤ y) (top : y ≤ r) (gap : y ≤ x+1) :
    arc n r y ≤ arc n r x + n^2 := by
  have h : (n-r)*(n+r-y-x) ≤ n*(2*n) := mul_le_mul (by linarith) (by linarith)
    (by linarith) (by linarith)
  have e := mul_le_mul h (show y-x ≤ 1 by linarith) (by linarith : 0 ≤ y-x)
    (by nlinarith : 0 ≤ n*(2*n))
  unfold arc
  linarith

theorem Plan.arc_to (P : Plan n r k D f) (le : r/2 ≤ u) (ur : u ≤ r)
    (y : ℚ) (uy : (u:ℚ) ≤ y) (top : y ≤ r) :
    f (r/2) ≤ f u + (arc n r y - arc n r (r/2)) + 2*n*D := by
  let g : ℕ → ℚ := fun x ↦ arc n r x + x*D
  have t : f (r/2) ≤ f u + g u - g (r/2) := by
    apply telescope le
    intro b l h
    have z := P.linear (b:=b) (by omega) (by omega) (by omega)
    unfold g
    rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
    unfold arc
    linarith [P.order]
  have a := arc_round (Nat.cast_nonneg (α:=ℚ) r) P.order (by positivity) (half_le r)
    (by linarith [Nat.cast_nonneg (α:=ℚ) r]) (half_ge r)
  have c := arc_mono P.order uy top
  have h := mul_le_mul_of_nonneg_right
    (show (u:ℚ) ≤ n by linarith [P.order]) P.nonneg
  unfold g at t
  linarith only [t,a,c,h,P.nsq,mul_nonneg (Nat.cast_nonneg (α:=ℚ) (r/2)) P.nonneg]

theorem Plan.mid_linear (P : Plan n r k D f) (large : n ≤ 2*r) :
    f (r/2) ≤ f (n/2) + ((n:ℚ)-r)^2*(n+r)/8 + 2*n*D := by
  have sub := P.sub
  have b : (n:ℚ) ≤ 2*r := by exact_mod_cast large
  have a := P.arc_to (u:=n/2) (by omega) (by omega) _ (half_le n) (by linarith)
  unfold arc at a
  linarith

theorem Plan.low_rank (P : Plan n r k D f) :
    f 0 ≤ bottom n r + ((n:ℚ)-r)*r*(2*n-r)/8 + 4*n*D := by
  have a := P.arc_to (u:=r) (by omega) le_rfl r le_rfl le_rfl
  unfold arc at a
  linarith only [a,P.base,P.d_le,P.tail]

#print axioms Plan.low_rank

end Cerny114
