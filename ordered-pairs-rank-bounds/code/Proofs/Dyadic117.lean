/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Orders114
public import Mathlib.Tactic.Ring

/-!
# An integer potential for a sequence of binary partitions
-/

@[expose] public section

noncomputable section

namespace Cerny117

/-- Integer upper envelope of the number of times elements can be
in the smaller child, down to a scale h. -/
def layers (h : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | p+1, n => layers h p n + (n-2^p*h)

theorem layers_le (h p n : ℕ) : layers h p n ≤ p*n := by
  induction p with
  | zero => simp [layers]
  | succ p ih => rw [layers,Nat.succ_mul]; omega

private theorem credit (h p m n : ℕ) (mh : h ≤ m) (mn : m ≤ n) :
    layers h p m + layers h p n + min (2*m) (2^p*h) ≤ layers h p (m+n)+h := by
  induction p with
  | zero => simp only [layers,pow_zero,one_mul]; omega
  | succ p ih =>
    simp only [layers,pow_succ',Nat.mul_assoc]
    omega

def fuel (z h p n : ℕ) := 6*z*layers h p n + 13*h*(n-h)

theorem fuel_le (z h p n : ℕ) : fuel z h p n ≤ (6*z*p+13*h)*n := by
  have b := Nat.mul_le_mul_left (6*z) (layers_le h p n)
  have c := Nat.mul_le_mul_left (13*h) (show n-h ≤ n by omega)
  rw [add_mul,mul_assoc (6*z)]
  exact Nat.add_le_add b c

private theorem fuel_order {k h z p m n : ℕ} (mh : h ≤ m) (mn : m ≤ n)
    (big : m+n ≤ 2^p*h) (bound : k ≤ 3*m) (pos : 1 ≤ h) :
    fuel z h p m + fuel z h p n + 2*(z*k+6*(h*h))+1 ≤ fuel z h p (m+n) := by
  have d := credit h p m n mh mn
  have s := Nat.mul_le_mul_left (6*z) (show layers h p m + layers h p n + m ≤
    layers h p (m+n) by omega)
  have e := Nat.mul_le_mul_left (13*h) (show m-h+(n-h)+h = m+n-h by omega).le
  have t := Nat.mul_le_mul_left z bound
  have l := Nat.mul_le_mul pos pos
  unfold fuel
  nlinarith only [s,e,t,l]

theorem fuel_split {k h z p m n : ℕ} (mh : h ≤ m) (nh : h ≤ n)
    (big : m+n ≤ 2^p*h) (left : k ≤ 3*m) (right : k ≤ 3*n) (pos : 1 ≤ h) :
    fuel z h p m + fuel z h p n + 2*(z*k+6*(h*h))+1 ≤ fuel z h p (m+n) := by
  rcases le_total m n with ord|ord
  · exact fuel_order mh ord big left pos
  rw [Nat.add_comm (fuel _ _ _ m),Nat.add_comm m n]
  exact fuel_order nh ord (by omega) right pos

end Cerny117
