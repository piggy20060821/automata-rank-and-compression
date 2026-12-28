/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Link151

/-!
# Numerical price of ordered separation and cyclic returns
-/

@[expose] public section

noncomputable section

namespace Cerny151

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V M j s t r : ℕ} {b ε : ℝ}


def boostBase (s : ℕ) := 16*s*s

theorem boostBase_pos (ps : 1 ≤ s) : 1 ≤ boostBase s :=
  Nat.mul_pos (Nat.mul_pos (by decide) ps) ps

theorem turnover (pt : 1 ≤ t) (big : t^3 ≤ n) :
    n ≤ n^2/t ∧ n^5 ≤ (2*(n^2/t))^3 := by
  have a : t ≤ n := (Nat.le_self_pow (by decide : 3 ≠ 0) t).trans big
  have b : n ≤ n^2/t := (Nat.le_div_iff_mul_le pt).mpr
    ((Nat.mul_le_mul_left n a).trans_eq (sq n).symm)
  have c : n^2 ≤ 2*(n^2/t)*t := by
    have j := Nat.mod_add_div (n^2) t
    have l := Nat.mod_lt (n^2) pt
    have g := Nat.le_mul_of_pos_right (n^2/t) pt
    rw [Nat.mul_comm t] at j
    rw [Nat.mul_assoc]
    omega
  refine ⟨b,Nat.le_of_mul_le_mul_right ?_ (pow_pos pt 3)⟩
  calc
    n^5*t^3 ≤ n^5*n := Nat.mul_le_mul_left _ big
    _ = (n^2)^3 := by ring
    _ ≤ (2*(n^2/t)*t)^3 := Nat.pow_le_pow_left c _
    _ = _ := mul_pow .. 

theorem allowance (ps : 1 ≤ s) (pt : 1 ≤ t) (below : n ≤ L) :
    let J := 9*Cerny149.width (boostBase s) t*(n+L+n)
    8*s*L ≤ J ∧ Cerny149.width s t*(31*s*L+L+n) ≤ J := by
  have c : 1 ≤ Cerny149.width s t := by unfold Cerny149.width; omega
  have z := Nat.le_mul_of_pos_left L ps
  have b : 33*s*Cerny149.width s t ≤ 9*Cerny149.width (boostBase s) t := by
    calc
      _ ≤ 33*s*(18*s*t) := Nat.mul_le_mul_left _ (width_le ps pt)
      _ = 594*(s*s*t) := by ring
      _ ≤ 9*(boostBase s*(8*t)) := by
        unfold boostBase
        nlinarith only [Nat.zero_le (s*s*t)]
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (Nat.le_succ _)).trans
        (show boostBase s*(8*t+1) ≤ Cerny149.width (boostBase s) t by unfold Cerny149.width; omega))
  have g : 33*s*Cerny149.width s t*L ≤ 9*Cerny149.width (boostBase s) t*(n+L+n) :=
    Nat.mul_le_mul b (by omega)
  refine ⟨?_,?_⟩
  · have d := Nat.le_mul_of_pos_right (33*s) c
    exact (Nat.mul_le_mul_right L (show 8*s ≤ 33*s*Cerny149.width s t by omega)).trans g
  apply le_trans _ g
  rw [show 33*s*Cerny149.width s t*L = Cerny149.width s t*(33*(s*L)) by ring]
  apply Nat.mul_le_mul_left
  rw [Nat.mul_assoc]
  omega

theorem enough_centres (_ps : 1 ≤ s) (size : n ≤ s*m) (small : 2*s*k ≤ n)
    (pos : 0 < n) : n < m + (m-k)*(2*s) := by
  have a : 0 < m := Nat.pos_of_mul_pos_left (pos.trans_le size)
  have b : n ≤ (m-k)*(2*s) := by
    rw [Nat.sub_mul,show m*(2*s) = 2*(s*m) by ring, Nat.mul_comm k]
    omega
  omega

#print axioms turnover
#print axioms allowance

end Cerny151
