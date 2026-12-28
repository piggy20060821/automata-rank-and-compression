/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Ladder149
public import Payment110

/-!
# A uniform subcubic length for all attainable ranks in the absence of omitted twins
-/

@[expose] public section

noncomputable section

namespace Cerny149

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny116

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z : Q} {u v w : List A}
    {n m k j t H L B J K D T G N : ℕ} {d b ε : ℝ} {f g h r : Q → ℝ} 
    {a : A} {w₀ : List A}
variable {s c i r₀ : ℕ}

theorem easy_payment (ps : 1 ≤ s) (r n : ℕ) :
    s*payment (n^2/(2*s)) (n*(n-1)/2) (n/(2*s)) r n ≤ n^3 := by
  refine (Nat.mul_le_mul_left s ?_).trans (bill n ps)
  apply Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le ..))
  have a : min n (n/(2*s)) - r ≤ n/(2*s) :=
    (Nat.sub_le ..).trans (min_le_right ..)
  rw [sq n]
  exact Nat.mul_le_mul a ((Nat.div_le_self ..).trans (Nat.mul_le_mul_left _ (Nat.sub_le ..)))

theorem from_avoid (ps : 1 ≤ s) (v : List A)
    (a : Exclude δ (2*s-1) ((Fintype.card Q)^2/(2*s))) (sz : 0 < Fintype.card Q) :
    ∃ w : List A, s*w.length ≤ Fintype.card Q^3 ∧ (out δ w).card ≤ (out δ v).card := by
  obtain ⟨w,h,t⟩ := a.breaks.pay sz v
  rw [show 2*s-1+1 = 2*s by omega,Nat.choose_two_right] at t
  rw [min_comm] at t
  exact ⟨w,(Nat.mul_le_mul_left s t).trans (easy_payment ps _ _),h⟩

theorem Safe.rank (safe : Safe δ (Fintype.card Q)) (sc : TransitiveAction δ)
    (ps : 1 ≤ s) (enough : threshold s ≤ Fintype.card Q) (v : List A) :
    ∃ w : List A, s*w.length ≤ Fintype.card Q^3 ∧ (out δ w).card ≤ (out δ v).card := by
  let n := Fintype.card Q
  let t := n^2/(2*s)
  let k := n/(2*s)
  let r := (out δ v).card
  have sz : 0 < Fintype.card Q := (show 1 ≤ 2*s by omega).trans ((threshold_ge ps).trans enough)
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
  exact from_avoid ps v (ladder sc safe j le_rfl z h
    (possible_drop poss (by omega)) enough) sz

#print axioms Safe.rank

end Cerny149
