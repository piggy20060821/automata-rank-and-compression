/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Bridge153

/-!
# Subcubic time to half rank in any strongly connected action
-/

@[expose] public section

noncomputable section

namespace Cerny153

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151 Cerny110 Cerny114 Cerny116

open scoped Classical
universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V M j s t r q W : ℕ} {b ε : ℝ}
    {I : Finset (Finset Q)} {f : Q → ℝ} {𝒢 : ℕ → Finset Q → Prop}
    {p : ℕ → ℕ} {i : ℕ}
    {Z : Q → Finset Q} {ℋ : Finset Q → Prop} {Dct : Finset (Finset Q)}
    {g : Q → Q} {w₀ : List A} {a₀ b₀ e l c : ℕ}
    {Exc : (Q → Q) → Finset Q} {A₀ : Finset ℕ}

theorem gap_count (sc : TransitiveAction δ)
    (ps : 1 ≤ s) (big : limitN s ≤ Fintype.card Q)
    (P : Prices δ u p) (gap : p i + J < p (i+1))
    (size : Fintype.card Q ≤ s*(Fintype.card Q-i))
    (time : v.length + (Fintype.card Q)^2/s ≤ J)
    (len : Fintype.card Q - 1 + v.length ≤ boost s s * Fintype.card Q)
    (dur : Fintype.card Q - 1 + v.length ≤ (Fintype.card Q)^2/s) :
    2*(Fintype.card Q-i) ≤ (out δ v).card := by
  obtain ⟨w,c,h,e⟩ := P.stop (i:=i) (by omega)
  have y : Fintype.card Q-i = (out δ w).card := by omega
  rw [y] at size ⊢
  have l := sum_le_sum (fun x m ↦ gap_double sc ps big P gap c e h size time len dur
    (x:=x) m)
  rw [sum_const,smul_eq_mul,sum_card_fiberwise_eq_card_filter] at l
  rw [Nat.mul_comm]
  exact l.trans (card_filter_le ..)

theorem duration (ps : 1 ≤ s) (big : limitN s ≤ n) : n ≤ n^2/s := by
  have h := (boost_up ps ps).trans (max_le_iff.mp big).1
  apply (Nat.le_div_iff_mul_le ps).mpr
  rw [sq]
  exact Nat.mul_le_mul_left _ h

theorem early_gap (sc : TransitiveAction δ)
    (ps : 2 ≤ s) (big : limitN s ≤ Fintype.card Q) (P : Prices δ u p)
    (shelf : i + Fintype.card Q/2 < Fintype.card Q) :
    p (i+1) ≤ p i + (Fintype.card Q)^2/s := by
  let n := Fintype.card Q
  have p₁ : 1 ≤ s := by omega
  have e : n ≤ s*(n-i) := (show n ≤ 2*(n-i) by unfold n;omega).trans
    (Nat.mul_le_mul_right _ ps)
  by_contra! gap
  have h := gap_count (v:=[]) sc p₁ big P gap e (by simp)
    ((Nat.sub_le ..).trans (Nat.le_mul_of_pos_left _ (p₁.trans (boost_up p₁ p₁))))
    ((Nat.sub_le ..).trans (duration p₁ big))
  rw [out,go_nil,card_univ] at h
  omega

theorem early_price (sc : TransitiveAction δ)
    (ps : 2 ≤ s) (big : limitN s ≤ Fintype.card Q) (P : Prices δ u p)
    (shelf : i + Fintype.card Q/2 ≤ Fintype.card Q) : p i ≤ i*((Fintype.card Q)^2/s) := by
  induction i with
  | zero =>
    have h := P.minimal 0 [] (.inr (by simpa using card_le_univ (out δ [])))
    simpa using h
  | succ i ih =>
    rw [Nat.succ_mul]
    exact (early_gap sc ps big P (by omega)).trans (Nat.add_le_add_right (ih (by omega)) _)

theorem half (sc : TransitiveAction δ)
    (ps : 2 ≤ s) (big : limitN s ≤ Fintype.card Q) (u : List A) :
    ∃ w : List A, s*w.length ≤ Fintype.card Q^3 ∧
      (out δ w).card ≤ max (out δ u).card (Fintype.card Q / 2) := by
  let n := Fintype.card Q
  obtain ⟨p,P⟩ := get_prices δ u
  obtain ⟨w,m,e⟩ := P.witness (n-n/2)
  have h : n/2 ≤ n := Nat.div_le_self _ _
  refine ⟨w,?_,?_⟩
  · have c := early_price sc ps big P (i:=n-n/2) (by change _ ≤ n;omega)
    rw [m]
    calc
      _ ≤ s*(n*(n^2/s)) := Nat.mul_le_mul_left _ (c.trans (Nat.mul_le_mul_right _ (Nat.sub_le ..)))
      _ = n*(s*(n^2/s)) := Nat.mul_left_comm ..
      _ ≤ n*n^2 := Nat.mul_le_mul_left _ (Nat.mul_div_le ..)
      _ = _ := (pow_succ' n 2).symm
  unfold reaches at e
  unfold n at *
  omega

#print axioms gap_count
#print axioms early_gap
#print axioms half

end Cerny153
