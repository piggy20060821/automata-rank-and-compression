/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Repeat156

/-!
# No uniform short growth rule in a positive quadratic interval
-/

@[expose] public section

noncomputable section

namespace Cerny156

namespace Growth

open Finset Cerny104 Cerny155.Redirect Cerny156.Redirect
open scoped Classical

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {S V C R P D E X Y Z : Finset Q} {L T h t l j i k b : ℕ} {u v w : List A} {x y : Q}

def bound (a c : ℕ) := windowCap (a*c^2)

/-- The parameter c pays for a block of at most c*n-1 letters. -/
theorem Forcing.impossible (f : Forcing δ L T k) {a c : ℕ}
    (pos : 0 < a) (cp : 0 < c)
    (size : 2 ≤ Fintype.card Q) (big : bound a c ≤ Fintype.card Q)
    (kp : 0 < k) (cost : k < c * Fintype.card Q)
    (time : L+Fintype.card Q ^ 2 / a ≤ T) : False := by
  let n := Fintype.card Q
  change k < c*n at cost
  have n2 : 2 ≤ n := size
  have h : n ≤ c*n := Nat.le_mul_of_pos_left _ cp
  obtain ⟨dn,cut⟩ := max_le_iff.mp big
  have scale : (c*n)^2 / (a*c^2) = n^2/a := by
    rw [mul_pow,mul_comm a,Nat.mul_div_mul_left _ _ (pow_pos cp 2)]
  obtain ⟨K,b,j,q,r,g,p⟩ := setting (a:=a*c^2) (by positivity)
    (dn.trans h) (h:=n^2/a) scale.le
  have fit := p.fit
  have timer : L+n^2/a ≤ T := time
  obtain ⟨v,R,P,s,len,localdeg⟩ :=
    f.root (U:=L+10*b) kp p.positive
      ((Nat.mul_le_mul (show k ≤ c*n by omega) h).trans
        (by rw [← pow_two];exact p.root)) (by omega) (by omega)
  have price : j*k ≤ b := (Nat.mul_le_mul_left j (by omega : k ≤ c*n-1)).trans p.fuel
  obtain ⟨l,t,X,u,sub,aX,bu,limit,gap,loss⟩ :=
    f.band s len (U:=L+10*b) le_rfl (by omega) p.space (h.trans_lt p.count) price
  have spent : n*q + g + l ≤ t := by
    have := Nat.mul_le_mul_right q h
    omega
  refine Cerny156.Crossing.no_many p.scale p.positive cut (h.trans p.many) aX
    ?_ limit loss p.pack spent ((Nat.mul_le_mul_right q (by omega)).trans p.bill)
  intro x hx
  obtain ⟨B,e,o⟩ := localdeg x (sub hx)
  exact ⟨B,e,fun y hy ↦ o y (sub hy)⟩

#print axioms Forcing.impossible

end Growth

end Cerny156
