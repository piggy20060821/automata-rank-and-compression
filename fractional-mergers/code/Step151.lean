/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Rates151

/-!
# A single increase in the cardinality of the avoided set
-/

@[expose] public section

noncomputable section

namespace Cerny151

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V M j s t r : ℕ} {b ε : ℝ}


open Cerny116

/-- Either the target has already been paid for, or every set on the next
level is affordable. Only one length allowance enters both conclusions. -/
theorem step_two [Nonempty Q] (sc : TransitiveAction δ) (two : Loss δ 2)
    (small : Cerny147.SmallQuotients δ (Fintype.card Q/(2*s)))
    (ps : 1 ≤ s) (st : s ≤ t) (size : Fintype.card Q ≤ s*X.card)
    (hard : Hard δ X ((Fintype.card Q)^2/s))
    (enough : (boost (boostBase s) t)^3 ≤ Fintype.card Q)
    (low : Exclude δ j ((Fintype.card Q)^2/boost (boostBase s) t))
    (target : List A)
    (bad : ¬∃ w : List A, s*w.length ≤ Fintype.card Q ^3 ∧
      (out δ w).card ≤ (out δ target).card) :
    Exclude δ (j+1) ((Fintype.card Q)^2/t) := by
  let n := Fintype.card Q
  let L := n^2/boost (boostBase s) t
  let M := n/(4*t)*(n-1)
  let k := Cerny149.width s t
  let J := M + 9*Cerny149.width (boostBase s) t*(n+L+n)
  have pt := ps.trans st
  have pa := boostBase_pos ps
  have pb := pt.trans (boost_up pa pt)
  have pn : 0 < n := Fintype.card_pos
  have e : boost (boostBase s) t ≤ n :=
    (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans enough
  obtain ⟨below,back⟩ := turnover pb enough
  change n^5 ≤ (2*L)^3 at back
  have od : J + L ≤ n^2/t := rates pa pt e
  have fit : J ≤ n^2/s := (Nat.le_add_right ..).trans (od.trans (Nat.div_le_div_left st ps))
  by_contra fail
  obtain ⟨v,c,z,f⟩ := Cerny116.pin low (show ¬ Exclude δ (j+1) (J+L) from
    fun q ↦ fail (q.mono le_rfl od))
  have nL : n ≤ L := below
  have LL := Nat.le_mul_of_pos_left L ps
  have vl : v.length ≤ L := c
  have room := allowance ps pt nL
  have safe : 8*(s*L) ≤ J := by
    have u := room.1
    rw [Nat.mul_assoc] at u
    exact u.trans (Nat.le_add_left ..)
  have wide : ((s*(8*t+1):ℕ):ℝ) + 8*t < (k:ℝ) := by
    unfold k Cerny149.width
    push_cast
    linarith
  have many := enough_centres ps size (Nat.mul_div_le n (2*s)) pn
  have price : M + k*(31*(s*L)+v.length+Fintype.card Q) ≤ J := by
    apply Nat.add_le_add_left
    apply le_trans _ room.2
    apply Nat.mul_le_mul_left
    rw [Nat.mul_assoc 31]
    omega
  have cost : (2*s+2*s)*(2*L) ≤ n^2/s := by
    rw [show (2*s+2*s)*(2*L) = 8*(s*L) by ring]
    exact safe.trans fit
  have height : (2*s+2*s)*(2*L)+2*Fintype.card Q ≤ 10*(s*L) := by
    rw [show (2*s+2*s)*(2*L) = 8*(s*L) by ring]
    omega
  obtain ⟨w,c,d⟩ := from_pin (N:=11*(s*L)) (T:=14*(s*L)) sc two small hard
    (at_scale sc ps pt size) (by positivity) wide (by unfold k Cerny149.width; omega) f
    (by omega : Fintype.card Q - 1 + v.length ≤ 2*L) (by omega)
    many cost height back (by omega) (by omega) (by omega) price fit target
  apply bad
  refine ⟨w,(Nat.mul_le_mul_left s c).trans ?_,d⟩
  have pay : s*(2*L) ≤ n^2 := by
    have p := (Nat.le_div_iff_mul_le ps).mp fit
    have a : 2*L ≤ J := by omega
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_right s a).trans p
  rw [Nat.mul_left_comm, pow_succ, Nat.mul_comm (_^2)]
  exact Nat.mul_le_mul_left n pay

#print axioms step_two

end Cerny151
