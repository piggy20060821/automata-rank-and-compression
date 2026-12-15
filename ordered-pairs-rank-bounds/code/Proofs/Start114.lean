/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Band114

/-!
# The first ranks and a single movable cutoff
-/

@[expose] public section

noncomputable section

namespace Cerny114

def front (n c A t : ℚ) : ℚ :=
  (n/2-A)*c^2 + (A-c-t)*min (c^2) (2*A*t)

variable {n r k a b u m j t : ℕ} {D : ℚ} {f : ℕ → ℚ}

private theorem Plan.till (P : Plan n r k D f) (start : n-r ≤ a) (lim : 2*a ≤ n)
    (A : ℚ) (lo : A ≤ a+1) :
    f (n/2) ≤ f (n-a) + ((n:ℚ)/2-A)*((n:ℚ)-r)^2 + 4*n*D := by
  have sub := P.sub
  have w := P.window_cap (show r/2 ≤ n/2 by omega)
    (show n/2 ≤ n-a by omega) (by omega)
  have l : ((n:ℚ)-r)^2 ≤ (n:ℚ)^2 := (sq_le_sq₀ (sub_nonneg.mpr P.order)
    (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℚ) r])
  have diff : (↑(n-a : ℕ):ℚ) - ↑(n/2 : ℕ) ≤ (n:ℚ)/2-A+2 := by
    rw [Nat.cast_sub (by omega : a ≤ n)]
    linarith [half_ge n]
  have z := mul_le_mul_of_nonneg_right diff (sq_nonneg ((n:ℚ)-r))
  linarith only [z,w,P.nsq,l]

theorem Plan.front (P : Plan n r k D f) {A : ℚ}
    (enough : (n:ℚ)-r ≤ A) (lim : 2*A ≤ n) :
    ∃ t : ℚ, 0 ≤ t ∧ (n:ℚ)-r + t ≤ A ∧
      f (n/2) ≤ Cerny114.front n ((n:ℚ)-r) A t + 8*n*D := by
  let a := ⌊A⌋₊
  have sub := P.sub
  have ap : 0 ≤ A := (sub_nonneg.mpr P.order).trans enough
  have la : (a:ℚ) ≤ A := Nat.floor_le ap
  have ua : A ≤ (a:ℚ)+1 := (Nat.lt_floor_add_one A).le
  have start : n-r ≤ a := Nat.le_floor (by rwa [Nat.cast_sub sub])
  have half : 2*a ≤ n := by
    exact_mod_cast (show 2*(a:ℚ) ≤ n by linarith)
  obtain ⟨t,ht,lo,prices⟩ := P.gate a start half
  have cap : (n:ℚ)-r+t ≤ a := by
    rw [← Nat.cast_sub sub]
    exact_mod_cast ht
  refine ⟨t,by positivity,cap.trans la,?_⟩
  let y := min (((n:ℚ)-r)^2) (2*A*t)
  have ny : 0 ≤ y := le_min (sq_nonneg _) (by positivity)
  have w : f (n-a) ≤ f (r-t) + ((↑(r-t : ℕ):ℚ)-↑(n-a : ℕ))*y + 2*n*D := by
    apply P.window (by omega) (by omega) (by omega) ny
    intro b l g band
    unfold y
    rw [← min_add_add_right]
    have z := mul_le_mul_of_nonneg_right la (Nat.cast_nonneg (α:=ℚ) t)
    exact le_min (P.cap _ (by omega) (by omega) band) (by linarith [prices b l g])
  rw [Nat.cast_sub (by omega : t ≤ r), Nat.cast_sub (by omega : a ≤ n)] at w
  have c := mul_le_mul_of_nonneg_right la ny
  have q := P.till start half A ua
  change f (n/2) ≤ ((n:ℚ)/2-A)*((n:ℚ)-r)^2 + (A-((n:ℚ)-r)-t)*y + 8*n*D
  linarith only [lo,w,q,c,P.nsq,P.d_le]

theorem front_coarse {n c A t : ℚ} (post : c+t ≤ A) (pos : 0 ≤ A) :
    front n c A t ≤ (n/2-A)*c^2 + A*(A-c)^2/2 := by
  have z := mul_le_mul_of_nonneg_left (min_le_right (c^2) (2*A*t))
    (show 0 ≤ A-c-t by linarith)
  unfold front
  linarith only [z,mul_nonneg pos (sq_nonneg (A-c-2*t))]

theorem front_fine {n c A t : ℚ} (room : c^2 ≤ A*(A-c)) :
    2*A*front n c A t ≤ 2*A*(n/2-c)*c^2 - c^4 := by
  unfold front
  rcases le_total (c^2) (2*A*t) with l|l
  · rw [min_eq_left l]
    linarith only [mul_le_mul_of_nonneg_right l (sq_nonneg c)]
  rw [min_eq_right l]
  have a : 0 ≤ 2*A*(A-c-t)-c^2 := by linarith
  have h := mul_nonneg (sub_nonneg.mpr l) a
  linarith only [h]

#print axioms Plan.front

end Cerny114
