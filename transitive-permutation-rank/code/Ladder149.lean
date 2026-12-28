/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Rates149

/-!
# A double-exponential cutoff for arbitrary fixed avoidance cardinalities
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

def cutoff (s j t : ℕ) := (1024*s*t)^(2^j)

theorem cutoff_succ (s j t : ℕ) :
    cutoff s (j+1) t = cutoff s j (boost s t) := by
  unfold cutoff boost
  rw [show 1024*s*(1024*s*t*t) = (1024*s*t)^2 by ring,← pow_mul,
      pow_succ 2 j,Nat.mul_comm (2^j)]

theorem cutoff_ge (ps : 1 ≤ s) (pt : 1 ≤ t) (j : ℕ) : t ≤ cutoff s j t := by
  induction j generalizing t with
  | zero =>
    unfold cutoff
    rw [pow_zero,pow_one]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) ps)
  | succ j ih =>
    rw [cutoff_succ]
    have a := boost_up ps pt
    exact a.trans (ih (pt.trans a))

theorem ladder [Nonempty Q] (sc : TransitiveAction δ) (safe : Safe δ (Fintype.card Q))
    (ps : 1 ≤ s) (st : s ≤ t) (size : Fintype.card Q ≤ s*X.card)
    (hard : Hard δ X ((Fintype.card Q)^2/s)) (drop : ∃ w, (go δ X w).card < X.card)
    (enough : cutoff s j t ≤ Fintype.card Q) :
    Exclude δ j ((Fintype.card Q)^2/t) := by
  induction j generalizing t with
  | zero =>
    intro S c
    rw [card_eq_zero.mp (show S.card = 0 by omega)]
    exact ⟨[],Nat.zero_le _,by simp⟩
  | succ j ih =>
    rw [cutoff_succ] at enough
    have a := st.trans (boost_up ps (ps.trans st))
    exact scale_step sc safe ps st size hard drop
      ((cutoff_ge ps (ps.trans a) j).trans enough) (ih a enough)

theorem bill (n : ℕ) (_ps : 1 ≤ s) :
    s * (n * (n^2/(2*s)) + n/(2*s) * n^2) ≤ n^3 := by
  have h := Nat.mul_le_mul_left n (Nat.mul_div_le (n^2) (2*s))
  have a := Nat.mul_le_mul_right (n^2) (Nat.mul_div_le n (2*s))
  nlinarith only [h,a]

def threshold (s : ℕ) := cutoff (2*s) (2*s-1) (2*s)

theorem threshold_ge (ps : 1 ≤ s) : 2*s ≤ threshold s :=
  cutoff_ge (by omega) (by omega) _

#print axioms ladder
#print axioms bill

end Cerny149
