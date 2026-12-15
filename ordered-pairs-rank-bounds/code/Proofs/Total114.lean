/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Prices114

/-!
# Assembling the exact leading term before the parameter choice
-/

@[expose] public section

noncomputable section

namespace Cerny114

private theorem small_area {n c t : ℚ} (lo : 0 ≤ c) (hi : c ≤ n/4) :
    bottom n (n-c) + c^3/2 + front n c (21*n/50) t ≤ quota n := by
  by_cases n0 : n = 0
  · have h : c = 0 := by linarith
    subst n c
    norm_num [quota,bottom,front]
  have hn : 0 < n := by rcases lt_or_gt_of_ne n0 with a|a <;> linarith
  have h : area1 n c ≤ n*quota n := by
    rcases le_total c (n/8) with z|z
    · exact price1 lo z
    rcases le_total c (3*n/16) with q|q
    · exact price2 z q
    exact price3 q hi
  have room : c^2 ≤ (21*n/50)*(21*n/50-c) := by
    have a := (sq_le_sq₀ lo (by positivity : 0 ≤ n/4)).mpr hi
    linarith [mul_le_mul_of_nonneg_left hi hn.le,sq_nonneg n]
  have a := front_fine (t:=t) (n:=n) room
  unfold area1 at h
  apply le_of_mul_le_mul_left _ hn
  linarith only [a,h]

private theorem cap_area {n c : ℚ} (lo : 0 ≤ c) (hi : c ≤ 2*n/5)
    (cover : ∀ A : ℚ, c ≤ A → 2*A ≤ n →
      ∃ t : ℚ, c+t ≤ A ∧ quota n < bottom n (n-c) + c^3/2 + front n c A t) :
    False := by
  have hn : 0 ≤ n := by linarith
  rcases le_total c (3*n/10) with z|z
  · obtain ⟨t,l,h⟩ := cover (21*n/50) (by linarith) (by linarith)
    rcases le_total c (n/4) with a|a
    · exact not_le.mpr h (small_area lo a)
    have u := price4 a z
    unfold area2 at u
    linarith only [h,u,front_coarse (n:=n) l (by positivity)]
  obtain ⟨t,l,h⟩ := cover (n/2) (by linarith) (by linarith)
  have u := price5 z hi
  unfold area3 at u
  linarith only [h,u,front_coarse (n:=n) l (by positivity)]

variable {n r k a b u m j t : ℕ} {D : ℚ} {f : ℕ → ℚ}

/-- The resulting finite estimate uses no asymptotic notation. -/
theorem Plan.total (P : Plan n r k D f) :
    f 0 ≤ 12997*(n:ℚ)^3/90000 + 12*n*D := by
  let c := (n:ℚ)-r
  have lo : 0 ≤ c := sub_nonneg.mpr P.order
  have hi : c ≤ n := by unfold c; linarith [Nat.cast_nonneg (α:=ℚ) r]
  have rs : (n:ℚ)-c = r := by unfold c; ring
  have nn : 0 ≤ (n:ℚ)*D := mul_nonneg (by positivity) P.nonneg
  change f 0 ≤ quota n + 12*n*D
  rcases le_total (n/2 : ℚ) c with z|z
  · have u := price7 z hi
    unfold area5 at u
    rw [rs] at u
    unfold c at u
    linarith only [P.low_rank,u,nn]
  have large : n ≤ 2*r := by
    unfold c at z
    exact_mod_cast (show (n:ℚ) ≤ 2*r by linarith)
  rcases le_total c (2*n/5) with a|a
  · by_contra! expensive
    apply cap_area lo a
    intro A l g
    obtain ⟨t,_,ht,s⟩ := P.front l g
    refine ⟨t,ht,?_⟩
    rw [rs]
    unfold c
    linarith only [P.tail,P.mid_cap large,expensive,s]
  obtain ⟨t,_,ht,s⟩ := P.front z (by linarith)
  have u := price6 a z
  unfold area4 at u
  rw [rs] at u
  unfold c at u
  have g := front_coarse (n:=(n:ℚ)) ht (by positivity)
  linarith only [P.tail,P.mid_linear large,nn,s,u,g]

#print axioms Plan.total

end Cerny114
