/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Fractions157

/-!
# Matching charges, graph horizon and independent-set variation
-/

@[expose] public section

noncomputable section

namespace Cerny157

namespace Size

open Finset Cerny149 Cerny156.Rigid Cerny156.Crossing
variable {n m k l i j r h e b c y a d z s t u v g U K R P V ρ : ℕ}

theorem bill (pn : 0 < n) (pr : 0 < r) :
    (4*r*(3*n)+1)*e ≤ r*(32*(n*e)) := by
  have h : 1 ≤ r*n := Nat.mul_pos pr pn
  calc
    _ ≤ (4*r*(3*n)+r*n)*e := Nat.mul_le_mul_right _ (Nat.add_le_add_left h _)
    _ = 13*(r*(n*e)) := by ring
    _ ≤ 32*(r*(n*e)) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

theorem mark_eq (ρ k n : ℕ) : frameBudget ρ k (3*n) = frameBudget ρ k 3 * n := by
  unfold frameBudget
  ring

/-- The integer m can be chosen much larger than the binary logarithm
while keeping the total graph time small. -/
theorem graph_time (pd : 0 < d) (vc : v = (3*k+2)*u) (mc : m = blocks n (d*v))
    (small : d*v ≤ n) (room : 5*d ≤ n) (maxp : P ≤ n*blocks n d)
    (allow : M + 4*(n*blocks n d) ≤ h) :
    P + n + graphBudget n k m (3*n) M (u*n) ≤ h := by
  have a := upper small
  rw [← mc] at a
  have b : m*v ≤ 2*blocks n d := by
    apply Nat.le_of_mul_le_mul_left _ pd
    have lb := lower (n:=n) pd
    calc
      _ = d*v*m := by ring
      _ ≤ 2*n := a
      _ ≤ 2*(d*blocks n d) := Nat.mul_le_mul_left 2 lb.le
      _ = _ := by ring
  have c : m*((3*k+2)*(u*n)) ≤ 2*(n*blocks n d) := by
    calc
      _ = (m*v)*n := by rw [vc]; ring
      _ ≤ _ := (Nat.mul_le_mul_right n b).trans (le_of_eq (by ring))
  have e : 5*n ≤ n*blocks n d := by
    have five := (Nat.le_div_iff_mul_le pd).mpr room
    rw [Nat.mul_comm 5]
    exact Nat.mul_le_mul_left _ (five.trans (Nat.le_succ _))
  unfold graphBudget
  omega

theorem width (e : 0 < k) : n*k+(n*k+32*(n*k))+2*n ≤ 40*(n*k) := by
  have := Nat.le_mul_of_pos_right n e
  omega

theorem time_budget (en : a ≤ n) (size : a*a ≤ n)
    (r₁ : r = blocks n a) (e₁ : e = blocks n (a*a))
    (pm : P ≤ n*e) (pk : 0 < k) (ak : a = 256*k) :
    P+n+n*e+4*r*(3*n)+(16*(n*r)+a*(40*(n*e))) ≤ n^2/k := by
  have pa : 0 < a := by omega
  have r₂ : a*r ≤ 2*n := r₁ ▸ upper en
  have e₂ : a*a*e ≤ 2*n := e₁ ▸ upper size
  have x : n ≤ n*e := Nat.le_mul_of_pos_right n (e₁ ▸ blocks_pos ..)
  have y : a*e ≤ 2*n :=
    (Nat.mul_le_mul_right e (Nat.le_mul_of_pos_right _ pa)).trans e₂
  apply (Nat.le_div_iff_mul_le pk).mpr
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 256)
  calc
    _ ≤ 256*((n*e+n*e+n*e+4*r*(3*n)+(16*(n*r)+a*(40*(n*e))))*k) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = n * (3*(a*e)+28*(a*r)+40*(a*a*e)) := by rw [ak];ring
    _ ≤ n * (256*n) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

theorem ready_time (ne : e ≤ r)
    (bound : P+n+n*e+4*r*(3*n)+(16*(n*r)+a*(40*(n*e))) ≤ h) :
    P+4*(n*e) ≤ h := by
  have := Nat.mul_le_mul_left n ne
  omega

#print axioms time_budget
#print axioms graph_time

end Size

end Cerny157
