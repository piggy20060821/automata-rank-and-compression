/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import ChainBudget

/-!
# Finite sharp bound at integer reciprocal exponents
-/

@[expose] public section

noncomputable section

namespace Cerny195
namespace Play

open Finset Cerny104 Cerny105
open scoped Classical

variable {k m s : ℕ} {R B L e : ℝ}

theorem Budget.bound (H : Budget k s R B L)
    (sp : 0 < s) (bn : 0 ≤ B) (rp : 0 < R) (rk : R ≤ k)
    (m2 : 2 ≤ m) (nonneg : 0 ≤ e)
    (short : (s:ℝ)*R^(m+1) < (k:ℝ)^(m+1))
    (transition : (1-e)*s ≤ (k:ℝ)^m) : L ≤ (m+e+s*ticket R)*B := by
  obtain ⟨h,P,C,q,prod,fee⟩ := H
  have sn : (0:ℝ) < s := Nat.cast_pos.mpr sp
  have cap := prod.trans (mul_le_mul_of_nonneg_left q.cap sn.le)
  have few : h ≤ m := by
    by_contra! big
    have hp : (k/R)^h ≤ (s:ℝ) := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      exact cap
    have u : (k/R)^(m+1) ≤ (s:ℝ) := (pow_le_pow_right₀
      ((one_le_div rp).mpr rk) big).trans hp
    rw [div_pow,div_le_iff₀ (by positivity)] at u
    exact short.not_ge u
  apply fee.trans
  apply mul_le_mul_of_nonneg_right _ bn
  apply add_le_add_left
  rcases few.eq_or_lt with he|he
  · subst h
    have big : 1-e ≤ P := le_of_mul_le_mul_left (by
      rw [mul_comm (s:ℝ) (1-e)]
      exact transition.trans prod) sn
    have saving : 1-e ≤ min 1 P := le_min (by linarith) big
    linarith only [q.pair m2,saving]
  have few' : (h:ℝ)+1 ≤ m := by exact_mod_cast he
  linarith only [q.raw,nonneg,few']

theorem Joint.staircase {Q A I : Type*} [Fintype Q] [DecidableEq Q] [Fintype I]
    {δ : A → Q → Q} {p : I → ℝ} {W : I → List A}
    (H : Joint δ (k+1) p W) (hk : 1 ≤ k) (kn : k+1 ≤ Fintype.card Q)
    (hs : s = Fintype.card Q-1) (rp : 0 < R) (rk : R ≤ k)
    (m2 : 2 ≤ m) (nonneg : 0 ≤ e)
    (short : (s:ℝ)*R^(m+1) < (k:ℝ)^(m+1))
    (transition : (1-e)*s ≤ (k:ℝ)^m) :
    ∃ v, (out δ v).card = 1 ∧ (v.length:ℝ) ≤ (m+e+s*ticket R)*bill p W := by
  obtain ⟨v,hv,pay⟩ := H.budget hk kn R
  rw [← hs] at pay
  exact ⟨v,hv,pay.bound (by omega) (bill_nn H.1 W) rp rk m2 nonneg short transition⟩

#print axioms Joint.staircase

end Play
end Cerny195
