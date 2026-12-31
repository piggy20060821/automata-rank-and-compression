/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Step151

/-!
# The rank bound when every nontrivial quotient is small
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

theorem two_ladder [Nonempty Q] (sc : TransitiveAction δ) (two : Loss δ 2)
    (small : Cerny147.SmallQuotients δ (Fintype.card Q/(2*s)))
    (ps : 1 ≤ s) (st : s ≤ t) (size : Fintype.card Q ≤ s*X.card)
    (hard : Hard δ X ((Fintype.card Q)^2/s))
    (enough : (cutoff (boostBase s) j t)^3 ≤ Fintype.card Q)
    (target : List A)
    (bad : ¬∃ w : List A, s*w.length ≤ Fintype.card Q ^3 ∧
      (out δ w).card ≤ (out δ target).card) :
    Exclude δ j ((Fintype.card Q)^2/t) := by
  induction j generalizing t with
  | zero =>
    intro S c
    rw [card_eq_zero.mp (show S.card = 0 by omega)]
    exact ⟨[],Nat.zero_le _,by simp⟩
  | succ j ih =>
    rw [cutoff_succ] at enough
    have p := boostBase_pos ps
    have a := st.trans (boost_up p (ps.trans st))
    exact step_two sc two small ps st size hard
      ((Nat.pow_le_pow_left (cutoff_ge p (ps.trans a) j) _).trans enough)
      (ih a enough) target bad

def level (s : ℕ) := (cutoff (boostBase (2*s)) (2*s-1) (2*s))^3

theorem level_ge (ps : 1 ≤ s) : 2*s ≤ level s :=
  (cutoff_ge (boostBase_pos (show 1 ≤ 2*s by omega)) (by omega) _).trans
    (Nat.le_self_pow (by decide : 3 ≠ 0) _)

theorem small_rank (two : Loss δ 2)
    (small : Cerny147.SmallQuotients δ (Fintype.card Q/(2*(2*s)))) (sc : TransitiveAction δ)
    (ps : 1 ≤ s) (enough : level s ≤ Fintype.card Q) (v : List A) :
    ∃ w : List A, s*w.length ≤ Fintype.card Q^3 ∧ (out δ w).card ≤ (out δ v).card := by
  let n := Fintype.card Q
  let t := n^2/(2*s)
  let k := n/(2*s)
  let r := (out δ v).card
  have sz : 0 < Fintype.card Q := (show 1 ≤ 2*s by omega).trans ((level_ge ps).trans enough)
  have poss : ∃ w, (out δ w).card ≤ r := ⟨v,le_rfl⟩
  by_cases all : ∀ X : Finset Q, max r k < X.card →
      ∃ w : List A, w.length ≤ t ∧ (go δ X w).card < X.card
  · obtain ⟨w,c,p⟩ := two_parts all
      (fun _ big _ ↦ cheap (possible_drop poss big)) univ
    rw [card_univ] at c
    exact ⟨w,(Nat.mul_le_mul_left s c).trans (easy_payment ps _ _),p⟩
  push Not at all
  obtain ⟨X,big,c⟩ := all
  have h : Hard δ X t := hard_iff.mpr fun w m ↦ (go_le ..).antisymm (c w m)
  have j : 1 ≤ 2*s := by omega
  have z : n ≤ 2*s*X.card := (Nat.div_lt_iff_lt_mul j).mp
    (show n/(2*s) < X.card by change k < _; omega) |>.le.trans_eq (Nat.mul_comm ..)
  have : Nonempty Q := Fintype.card_pos_iff.mp sz
  by_contra bad
  have not_paid : ¬∃ w : List A, (2*s)*w.length ≤ Fintype.card Q ^3 ∧
      (out δ w).card ≤ (out δ v).card := by
    rintro ⟨w,c',d⟩
    exact bad ⟨w,(Nat.mul_le_mul_right w.length (show s ≤ 2*s by omega)).trans c',d⟩
  exact bad (from_avoid ps v (two_ladder sc two small j le_rfl z h enough v not_paid) sz)

#print axioms small_rank

end Cerny151
