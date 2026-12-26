/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Crossing156

/-!
# Finite parameter choice for simultaneous price decreases
-/

@[expose] public section

noncomputable section

namespace Cerny156

namespace Redirect

open Finset Cerny104 Cerny155.Redirect
open scoped Classical

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {S V X Y : Finset Q} {L h a n K b j q d r g : ℕ} {u v : List A}

/-- K is both the maximum admitted closed degree and the number of
price intervals. The auxiliary integer q will also be the matching size. -/
structure Setting (n h K b j q d r g : ℕ) : Prop where
  positive : 0 < K
  scale : 0 < d
  many : n ≤ q*d
  root : n^2 ≤ b*K
  fit : 11*b+n ≤ h
  space : K*(n*q+g) ≤ 3*b
  count : n < K*(j/2+1)
  fuel : j*(n-1) ≤ b
  pack : 2*K*r ≤ j/2
  bill : (2*b+1)*q ≤ r*g

def density (a : ℕ) := 4*(72*a)^3

theorem setting (pos : 0 < a) (large : density a ≤ n) (time : n^2/a ≤ h) :
    ∃ K b j q r g, Setting n h K b j q (density a) r g := by
  let K := 72*a
  let d := 4*K^3
  let q := n/d+1
  let j := 12*K^2*q
  let b := j*n
  let r := 3*K*q
  let g := 12*K*q*n
  have pk : 0 < K := by unfold K;omega
  have pd : 0 < d := by unfold d;positivity
  have dn : d ≤ n := large
  have pn : 0 < n := pd.trans_le dn
  have pj : 0 < j := by unfold j q;positivity
  have bn : n ≤ b := Nat.le_mul_of_pos_left _ pj
  have low : n < q*d := by
    rw [mul_comm]
    exact Nat.lt_mul_div_succ n pd
  have high : q*d ≤ 2*n := by
    rw [mul_comm,show q = n/d+1 from rfl,Nat.mul_succ]
    have := Nat.mul_div_le n d
    omega
  have key : b*K = 3*(q*d)*n := by unfold b j d;ring
  have bd : 12*b ≤ h := by
    apply le_trans _ time
    apply (Nat.le_div_iff_mul_le pos).mpr
    apply le_of_mul_le_mul_left _ (show 0 < 6 by decide)
    calc
      _ = b*K := by unfold K;ring
      _ = 3*(q*d)*n := key
      _ ≤ 3*(2*n)*n := Nat.mul_le_mul_right n (Nat.mul_le_mul_left 3 high)
      _ = _ := by ring
  refine ⟨K,b,j,q,r,g,pk,pd,low.le,?_,by omega,?_,?_,?_,?_,?_⟩
  · rw [key,pow_two]
    exact Nat.mul_le_mul_right n (by omega)
  · have l : K*(n*q) ≤ b := by
      calc
        _ = 1 * (K*(n*q)) := by ring
        _ ≤ (12*K)*(K*(n*q)) := Nat.mul_le_mul_right _ (by omega)
        _ = b := by unfold b j;ring
    rw [Nat.mul_add,show K*g = b by unfold g b j;ring]
    omega
  · have e : 3*(q*d) = K*j := by unfold d j;ring
    have x := Nat.lt_mul_div_succ j (by decide : 0 < 2)
    have y := Nat.mul_lt_mul_of_pos_left x pk
    rw [← e,mul_left_comm K 2] at y
    omega
  · exact Nat.mul_le_mul_left j (Nat.sub_le _ _)
  · apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    exact le_of_eq (by unfold j r;ring)
  · calc
      _ ≤ (3*b)*q := Nat.mul_le_mul_right _ (by omega)
      _ = r*g := by unfold r g b j;ring

#print axioms setting

end Redirect

end Cerny156
