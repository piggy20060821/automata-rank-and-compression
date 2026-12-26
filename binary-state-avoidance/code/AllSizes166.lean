/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Every166

/-!
# State counts and the avoiding and resetting inequalities
-/

@[expose] public section

noncomputable section

namespace Cerny166

open Finset Pressure
open scoped Classical
variable {m V t k n h b L : ℕ}

structure Geometry (b n V m L : ℕ) : Prop where
  many : 2 ≤ b
  size : n = 40*m+L
  side : 4 ≤ V
  square : m = V*V
  large : 40*b*m ≤ n
  small : n < 160*b*m

theorem shape (b n : ℕ) (p : 2 ≤ b) (a : 640*b ≤ n) :
    ∃ V m L, Geometry b n V m L := by
  let V := (n/(40*b)).sqrt
  have f : 4 ≤ V := Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le (by omega : 0<40*b)).mpr
    (by omega))
  have up : 40*b*(V*V) ≤ n := (Nat.mul_le_mul_left _ (Nat.sqrt_le _)).trans
    (Nat.mul_div_le _ _)
  have down : n < ((V+1)*(V+1))*(40*b) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0<40*b)).mp (Nat.lt_succ_sqrt _)
  have u := Nat.mul_le_mul_right (V*V) (show 40 ≤ 40*b by omega)
  refine ⟨V,V*V,n-40*(V*V),p,by omega,f,rfl,up,?_⟩
  apply down.trans_le
  apply (Nat.mul_le_mul_right (40*b) (show (V+1)*(V+1) ≤ 4*(V*V) by nlinarith)).trans
  exact le_of_eq (by ring)

theorem Geometry.basics (g : Geometry b n V m L) :
    0 < m ∧ 0 < L ∧ 2 ≤ n ∧ m ≤ n ∧ n ≤ 2*L ∧
    n*(b-1) ≤ b*L ∧ 2*(L+78*m+1) ≤ 3*n := by
  have e := g.size
  have u := g.side
  have a := g.many
  have r := g.large
  have i : 16 ≤ m := (Nat.mul_self_le_mul_self u).trans g.square.ge
  have t : 80*m ≤ n := (Nat.mul_le_mul_right _ (show 80 ≤ 40*b by omega)).trans r
  refine ⟨by omega,by omega,by omega,by omega,by omega,?_,by omega⟩
  rw [Nat.mul_sub,Nat.mul_one,Nat.sub_le_iff_le_add]
  nlinarith

theorem Geometry.reset_price (g : Geometry b n V m L) {d : ℕ}
    (j : L*(18*m+1) ≤ d) : n^2 ≤ 18*b*d := by
  have a := g.basics.2.2.2.2.1
  have r := Nat.mul_le_mul a g.small.le
  calc n^2 ≤ 2*L*(160*b*m) := by rw [sq]; exact r
       _ ≤ 18*b*(L*(18*m+1)) := by nlinarith
       _ ≤ 18*b*d := Nat.mul_le_mul_left _ j

theorem Geometry.avoid_price (g : Geometry b n V m L) {d : ℕ}
    (j : (horizon n V+2)*(17*m+2) ≤ d) :
    n^3 ≤ (640*b)^3 * (Nat.log 2 n) * d^2 := by
  obtain ⟨p,f,_⟩ := log_window g.basics.2.2.1
  let t := horizon n V
  have h : V ≤ 64*rootLog n*(t+1) :=
    (Nat.lt_mul_div_succ V (show 0 < 64*rootLog n by omega)).le
  have d₀ : 17*((t+1)*m) ≤ d :=
    (show 17*((t+1)*m) ≤ (t+2)*(17*m+2) by nlinarith).trans j
  have g₁ : m ≤ (64*rootLog n*(t+1))^2 :=
    g.square.le.trans (by rw [sq];exact Nat.mul_self_le_mul_self h)
  calc
    n^3 ≤ (160*b*m)^3 := Nat.pow_le_pow_left g.small.le 3
    _ = (160*b)^3 * m * m^2 := by ring
    _ ≤ (160*b)^3 * (64*rootLog n*(t+1))^2 * m^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ g₁)
    _ = (160*b)^3 * 4096 * (rootLog n*rootLog n) * ((t+1)*m)^2 := by ring
    _ ≤ (160*b)^3 * 4096 * (4*Nat.log 2 n) * ((t+1)*m)^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ f)
    _ ≤ (640*b)^3 * (Nat.log 2 n) * (17*((t+1)*m))^2 := by
      rw [show (160*b)^3 * 4096 * (4*Nat.log 2 n) * ((t+1)*m)^2 =
        256 * ((640*b)^3 * (Nat.log 2 n) * ((t+1)*m)^2) by ring]
      rw [show (640*b)^3 * (Nat.log 2 n) * (17*((t+1)*m))^2 =
        289 * ((640*b)^3 * (Nat.log 2 n) * ((t+1)*m)^2) by ring]
      exact Nat.mul_le_mul_right _ (by decide)
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left d₀ 2)

#print axioms Geometry.avoid_price
#print axioms Geometry.reset_price

end Cerny166
