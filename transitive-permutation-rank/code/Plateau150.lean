/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Degrees150

/-!
# An integer bound for approximate incidence balance
-/

@[expose] public section

noncomputable section

namespace Cerny150

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {n m k j t H L B J K D T G N d s i r M U V : ℕ} {ε b : ℝ}
    {I : Type*} [Fintype I] {p : I → ℝ} {W : I → List A}

/-- If each step increases a count by more than one Nth, the
count must double in every block of N steps. -/
theorem plateau (f : ℕ → ℕ) (p : 0 < N) (lim : f (N*d) < 2^d * f 0) :
    ∃ j < N*d, N * (f (j+1) - f j) ≤ f j := by
  by_contra! inc
  have grow (j : ℕ) (h : j < N*d) : N * f j + f j ≤ N * f (j+1) := by
    have t := inc j h
    rw [Nat.mul_sub_left_distrib] at t
    omega
  have block (j : ℕ) (h : j+N ≤ N*d) : 2 * f j ≤ f (j+N) := by
    have step (a : ℕ) (ha : a ≤ N) : N * f j + a * f j ≤ N * f (j+a) := by
      induction a with
      | zero => simp
      | succ a ih =>
        have z := ih (by omega)
        have le := Nat.le_of_mul_le_mul_left (show N * f j ≤ N * f (j+a) by omega) p
        have g := grow (j+a) (by omega)
        rw [Nat.succ_mul,← Nat.add_assoc j a 1]
        omega
    apply Nat.le_of_mul_le_mul_left _ p
    simpa only [two_mul,mul_add] using step N le_rfl
  have total (j : ℕ) (h : j ≤ d) : 2^j * f 0 ≤ f (N*j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc,Nat.mul_succ]
      apply (Nat.mul_le_mul_left 2 (ih (by omega))).trans
      exact block _ (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h)
  exact (not_le.mpr lim) (total d le_rfl)

theorem near_degrees (st : ST δ) (S : Finset Q) (sz : 0 < S.card)
    (t : 0 < T) (sm : Fintype.card Q < 2^d) :
    ∃ j < Fintype.card Q * T * (d * S.card), ∀ x,
      let m := (orbit δ S j).card * S.card
      T * m ≤ Fintype.card Q * T * degree δ S j x + m ∧
      Fintype.card Q * T * degree δ S j x ≤ T * m + m := by
  let n := Fintype.card Q
  let f (i : ℕ) := (orbit δ S i).card * S.card
  have pn : 0 < n := sz.trans_le (card_le_univ S)
  have bound (i : ℕ) : f i < 2^(d*S.card) * f 0 := by
    have h : (orbit δ S i).card < 2^(d*S.card) := by
      rw [pow_mul]
      exact (orbit_bound ..).trans_lt (Nat.pow_lt_pow_left sm sz.ne')
    have l : S.card ≤ f 0 :=
      Nat.le_mul_of_pos_left _ (card_pos.mpr (orbit_nonempty ..))
    exact (Nat.mul_lt_mul_of_pos_right h sz).trans_le (Nat.mul_le_mul_left _ l)
  obtain ⟨j,l,e⟩ := plateau f (Nat.mul_pos pn t) (bound (n*T*(d*S.card)))
  have pair (x y : Q) : n*T*degree δ S j y ≤ n*T*degree δ S j x + f j := by
    have h := (Nat.mul_le_mul_left (n*T) (degrees st S j x y)).trans e
    rw [Nat.mul_sub_left_distrib] at h
    omega
  refine ⟨j,l,fun x ↦ ?_⟩
  have lo := sum_le_sum (s:=univ) fun y _ ↦ pair x y
  have hi := sum_le_sum (s:=univ) fun y _ ↦ pair y x
  rw [← mul_sum,degree_sum,sum_const,smul_eq_mul,card_univ,mul_assoc] at lo
  rw [sum_const,smul_eq_mul,card_univ,sum_add_distrib,← mul_sum,degree_sum,
    sum_const,smul_eq_mul,card_univ,mul_assoc n T ((orbit δ S j).card * S.card),← Nat.mul_add n] at hi
  exact ⟨Nat.le_of_mul_le_mul_left lo pn,Nat.le_of_mul_le_mul_left hi pn⟩

#print axioms near_degrees

end Cerny150
