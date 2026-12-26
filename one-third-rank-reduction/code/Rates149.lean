/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Cut149

/-!
# One avoidance step on explicit scales
-/

@[expose] public section

noncomputable section

namespace Cerny149

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny116

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z : Q} {u v w : List A}
    {n m k j t H L B J K D T G N : ℕ} {d b ε : ℝ} {f g h r : Q → ℝ} 
    {a : A} {w₀ : List A}
variable {s c i r₀ : ℕ}

def boost (s t : ℕ) := 1024*s*t*t
def width (s t : ℕ) := s*(8*t+1)+8*t+1

theorem boost_up (ps : 1 ≤ s) (pt : 1 ≤ t) : t ≤ boost s t :=
  Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by decide) ps) pt)

theorem width_le (ps : 1 ≤ s) (pt : 1 ≤ t) : width s t ≤ 18*s*t := by
  have z := Nat.mul_le_mul_left s pt
  have a := Nat.mul_le_mul_right t ps
  have j : width s t = 8*(s*t) + s + 8*t + 1 := by unfold width; ring
  rw [j, Nat.mul_assoc]
  omega

theorem steps_le (pt : 1 ≤ t) (n : ℕ) :
    n ≤ 8*t + n/(4*t)*(4*t) := by
  have h := Nat.mod_lt n (show 0 < 4*t by omega)
  have e := Nat.mod_add_div n (4*t)
  rw [Nat.mul_comm _ (4*t)]
  omega

theorem rates (ps : 1 ≤ s) (pt : 1 ≤ t) (enough : boost s t ≤ n) :
    (n/(4*t))*(n-1) + 9*width s t*(n + n^2/boost s t + n) +
      n^2/boost s t ≤ n^2/t := by
  let L := n^2/boost s t
  have a : 4*t*(n/(4*t)*(n-1)) ≤ n^2 := by
    rw [← Nat.mul_assoc,sq]
    exact Nat.mul_le_mul (Nat.mul_div_le ..) (Nat.sub_le ..)
  have b : 1024*s*t*t*n ≤ n^2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ enough
  have c : 1024*s*t*t*L ≤ n^2 := Nat.mul_div_le .. 
  have f := width_le ps pt
  have x : 9*width s t*t ≤ 162*s*t*t :=
    (Nat.mul_le_mul_right t (Nat.mul_le_mul_left 9 f)).trans_eq (by ring)
  have e : t ≤ 162*s*t*t :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by decide) ps) pt)
  have p : (9*width s t*(n+L+n)+L)*t ≤ 350*s*t*t*(n+L) := by
    calc
      _ = 9*width s t*t*(n+L+n) + t*L := by ring
      _ ≤ 162*s*t*t*(n+L+n) + 162*s*t*t*L :=
        Nat.add_le_add (Nat.mul_le_mul_right _ x) (Nat.mul_le_mul_right _ e)
      _ = 324*(s*t*t*(n+L)) := by ring
      _ ≤ 350*(s*t*t*(n+L)) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring
  apply (Nat.le_div_iff_mul_le pt).mpr
  change (n/(4*t)*(n-1) + 9*width s t*(n+L+n) + L)*t ≤ _
  nlinarith only [a,b,c,p,Nat.zero_le (n^2)]

#print axioms rates

/-- A single law is sufficient even when the comparison set has only
1/s of the states. -/
theorem at_scale [Nonempty Q] (sc : TransitiveAction δ)
    (ps : 1 ≤ s) (pt : 1 ≤ t) (size : Fintype.card Q ≤ s*X.card) :
    Spread δ (ones univ - ((s*(8*t+1):ℕ):ℝ) • ones X)
      ((Fintype.card Q/(4*t))*(Fintype.card Q - 1)) (8*t:ℝ) := by
  have a : 0 < (t:ℝ) := Nat.cast_pos.mpr pt
  apply compare_all sc (d:=8*t) (by positivity) le_rfl (by positivity)
  · rw [card_univ]
    push_cast
    have z : (Fintype.card Q:ℝ) ≤ s*(X.card:ℝ) := by exact_mod_cast size
    nlinarith [mul_le_mul_of_nonneg_right z (show (0:ℝ) ≤ 8*t+1 by positivity)]
  rw [card_univ,show 8*(t:ℝ)/2 = 4*t by ring]
  exact_mod_cast steps_le pt (Fintype.card Q)

theorem scale_step [Nonempty Q] (sc : TransitiveAction δ)
    (safe : Safe δ (Fintype.card Q)) (ps : 1 ≤ s) (st : s ≤ t)
    (size : Fintype.card Q ≤ s*X.card)
    (hard : Hard δ X ((Fintype.card Q)^2/s)) (drop : ∃ w, (go δ X w).card < X.card)
    (enough : boost s t ≤ Fintype.card Q)
    (low : Exclude δ j ((Fintype.card Q)^2/boost s t)) :
    Exclude δ (j+1) ((Fintype.card Q)^2/t) := by
  have pt := ps.trans st
  have a := rates ps pt enough
  have h := a.trans (Nat.div_le_div_left st ps)
  have k : ((s*(8*t+1):ℕ):ℝ) + 8*t < (width s t:ℝ) := by
    unfold width
    push_cast
    linarith
  exact exclude_next sc safe (at_scale sc ps pt size) (by positivity)
    hard drop k (by unfold width; omega) le_rfl ((Nat.le_add_right _ _).trans h) a low

#print axioms scale_step

end Cerny149
