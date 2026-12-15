/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Bill114
public import Total114

/-!
# A finite bound at every chosen rank stability scale
-/

@[expose] public section

noncomputable section

namespace Cerny114

open Finset Cerny104 Cerny105 Cerny110

variable {Q A : Type*} [DecidableEq Q] {δ : A → Q → Q}
    {X Y Z U V W S T : Finset Q} {x y z : Q} {u v w : List A}
    {n m r t i j k h l d e b s L B D : ℕ}

variable [Fintype Q] {T' E : ℕ → Finset Q} {J : Finset ℕ}

/-- The first parameter is the maximum number of strict rank drops
tested in selecting a short word. The last parameter covers the
square root of the rank tolerance times the number of states. -/
theorem stable_bound (H : Stable δ v e) (sz : 0 < Fintype.card Q)
    (enough : Fintype.card Q ≤ j*(e+1)) (error : (e+1)*Fintype.card Q ≤ k*k) (ok : e+1 ≤ k)
    (z : List A) :
    ∃ w : List A, 90000*w.length ≤ 12997*(Fintype.card Q)^3 +
      1080000*Fintype.card Q*loss (Fintype.card Q) v.length j k ∧
      (out δ w).card ≤ (out δ z).card := by
  obtain ⟨p,P⟩ := get_prices δ z
  obtain ⟨w,h,b⟩ := P.finish
  have u := (P.plan H sz enough error ok).total
  rw [fee,Nat.sub_zero,← h] at u
  refine ⟨w,?_,b⟩
  apply Nat.cast_le (α:=ℚ) |>.mp
  push_cast
  linarith only [u]

/-- The tolerance and band parameters can be chosen uniformly, including
orders far smaller than the number of scales. -/
theorem scales (n : ℕ) {P : ℕ} (pos : 0 < P) :
    ∃ e k : ℕ, n ≤ P^2*(e+1) ∧ (e+1)*n ≤ k*k ∧ e+1 ≤ k ∧ P*k ≤ n + P*(P+1) := by
  let e := n/(P^2)
  let y := n/P+1
  have h : 0 < P^2 := by positivity
  have rz : n < P^2*(e+1) := by
    rw [Nat.mul_succ]
    unfold e
    have := Nat.div_add_mod n (P^2)
    have := Nat.mod_lt n h
    omega
  have a : P*e ≤ n/P := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [show P*e*P = P^2*e by ring]
    exact Nat.mul_div_le ..
  have b : n ≤ P*y := by
    unfold y
    rw [Nat.mul_succ]
    have := Nat.div_add_mod n P
    have := Nat.mod_lt n pos
    omega
  have d : e ≤ P*e := Nat.le_mul_of_pos_left e pos
  refine ⟨e,y+P,rz.le,?_,by unfold y; omega,?_⟩
  · have c := Nat.mul_le_mul_right y (show P*e ≤ y by unfold y; omega)
    have d' := Nat.mul_le_mul_left e b
    nlinarith only [c,d',b,Nat.zero_le (P*P),Nat.zero_le (P*y)]
  have u := Nat.mul_div_le n P
  unfold y
  nlinarith

/-- The additive coefficient, left symbolic to avoid evaluating a large power. -/
def overhead (P H : ℕ) :=
  P*(P+1) + 1080000*(7+(2*H+1)*(P^2+1)+H)

theorem overhead_large (P H : ℕ) : 90000 ≤ overhead P H := by
  unfold overhead
  omega

theorem absorb {P H : ℕ} (pos : 0<n) (big : 10800000 ≤ P)
    (lt : l ≤ H*n) (kcost : P*k ≤ n + P*(P+1)) :
    1080000*loss n l (P^2) k ≤ n*n + overhead P H*n := by
  have u := Nat.mul_le_mul_right n ((Nat.mul_le_mul_right k big).trans kcost)
  have width' := Nat.mul_le_mul_right (P^2+1) (show 2*l+n ≤ 2*(H*n)+n by omega)
  unfold loss overhead
  linarith only [u,width',lt,show 1 ≤ n from pos]

/-- All local estimates have now been combined. This statement permits
any state set that is finite and any alphabet type. -/
theorem connected_bound {P H : ℕ} (big : 10800000 ≤ P)
    (height : 4^(P^2) ≤ H) (sc : TransitiveAction δ) (z : List A) :
    ∃ w : List A, 90000*w.length ≤ 12998*(Fintype.card Q)^3 +
      overhead P H*(Fintype.card Q)^2 ∧ (out δ w).card ≤ (out δ z).card := by
  by_cases sz : 0 < Fintype.card Q
  · obtain ⟨e,k,high,error,ok,kcost⟩ := scales (Fintype.card Q) (P:=P) (by omega)
    obtain ⟨v,cost,S⟩ := select_word sc sz high
    obtain ⟨w,l,r⟩ := stable_bound S sz high error ok z
    have b := absorb sz big (cost.trans (Nat.mul_le_mul_right _ height)) kcost
    have a := Nat.mul_le_mul_left (Fintype.card Q) b
    refine ⟨w,?_,r⟩
    linarith only [l,a]
  refine ⟨[],by simp,?_⟩
  have h := card_le_univ (out δ [])
  omega

#print axioms connected_bound

end Cerny114
