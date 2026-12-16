/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Refill132

/-!
# The cumulative price through the last minimum-rank output
-/

@[expose] public section

noncomputable section

namespace Cerny132

open Finset Cerny104 Cerny105 Cerny106

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {x y z : Q} {t u v w f : List A} {C I J R S T Y Z : Finset Q}
    {r i j k K q e B n : ℕ}

namespace Capacity

variable (P : Capacity δ C r K)
include P

theorem stages (E : Repair δ C K B) (ht : out δ t = C) (st : go δ C t = C)
    (k : r < C.card) (j : ℕ) (l : j ≤ r) :
    ∃ w : List A, Fits δ C w ∧
      2 * w.length + j ≤ 2*j*(Fintype.card Q - C.card + 1 + t.length + (K-2)*B) + j*j ∧
      ∃ Y, Filled δ C K w Y ∧ Y.card = j := by
  induction j with
  | zero => exact ⟨[],fits_nil ..,by simp,∅,by simp [Filled],rfl⟩
  | succ j ih =>
    obtain ⟨w,a,c,Y,h,m⟩ := ih (Nat.le_of_succ_le l)
    obtain ⟨v,b,d,z⟩ := P.next E ht st k a h (m.trans_lt l)
    rw [m] at d z
    refine ⟨v,b,?_,z⟩
    let L := Fintype.card Q - C.card + 1 + t.length + (K-2)*B
    have eq : 2*(j+1)*L + (j+1)*(j+1) = 2*j*L+j*j + 2*L + 2*j+1 := by ring
    rw [eq]
    unfold L
    omega

theorem large (k : r < C.card) : 2 ≤ K := by
  rw [P.size] at k
  by_contra! h
  have b := Nat.mul_le_mul_left r (show K ≤ 1 by omega)
  rw [Nat.mul_one] at b
  exact k.not_ge b

theorem total (E : Repair δ C K B) (ht : out δ t = C) (st : go δ C t = C)
    (k : r < C.card) :
    ∃ v : List A, (out δ v).card = r ∧
      2*v.length ≤ 2*t.length + 2*(C.card - 2*r)*B +
        2*r*(Fintype.card Q - C.card + t.length) + r*(r+1) := by
  obtain ⟨w,_,cost,Y,h,l⟩ := P.stages E ht st k r le_rfl
  refine ⟨t++w,by rw [out_append,ht,P.terminal h l],?_⟩
  have e : C.card - 2*r = r*(K-2) := by
    rw [P.size,Nat.mul_sub,Nat.mul_comm r 2]
  rw [List.length_append,e]
  let d := Fintype.card Q - C.card
  have calcCost : 2*r*(d+1+t.length+(K-2)*B)+r*r+2*t.length =
      2*t.length+2*(r*(K-2))*B+2*r*(d+t.length)+r*(r+1)+r := by ring
  unfold d at calcCost
  omega

end Capacity

theorem fall (a : ℕ) : a*(a-1) + a = a*a := by
  cases a with
  | zero => simp
  | succ a => rw [Nat.succ_sub_one]; ring

theorem account {m : ℕ} (nq : n = m+q) (a : 2*r ≤ m) (b : e ≤ q)
    (c : 2*i ≤ 2*e + 2*(m-2*r)*(n+e) + 2*r*(q+e) + r*(r+1)) :
    i + r*(r-1)/2 + q*(q-1) + (q-e)*(m-r+1) ≤ (n-r)^2 := by
  have exactPrice :
      (2*e + 2*(m-2*r)*(n+e) + 2*r*(q+e) + r*(r+1)) + r*r + 2*(q*q) +
        2*((q-e)*(m-r+1)) = 2*(n-r)^2 + r + 2*q := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le a
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le b
    have m' : m-r = r+d := by omega
    have n' : n-r = r+d+e+l := by omega
    rw [m',n',nq,hd,hl,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
    ring
  have f := fall q
  have g := fall r
  omega

end Cerny132
