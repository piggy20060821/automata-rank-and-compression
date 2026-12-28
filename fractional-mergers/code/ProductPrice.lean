/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import Last195

/-!
# Keeping a whole unit at the transition between two integer bounds
-/

@[expose] public section

noncomputable section

namespace Cerny195
namespace Play

open Finset Cerny104 Cerny105
open scoped Classical

/-- The payment for a nonterminal step is at most exp(-a), where a is the
number of extra sites tested times the fraction of extra sites retained. -/
def ticket (a : ℝ) := Real.exp (-a)

theorem ticket_rational {a : ℝ} (ha : 0 ≤ a) : ticket a ≤ 1 / (1+a) := by
  unfold ticket
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by simpa [add_comm] using Real.add_one_le_exp a)

/-- Deficit accumulated on two consecutive or separated retained steps. -/
theorem two_savings {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min 1 (a*b) ≤ a/(1+a) + b/(1+b) := by
  have ia : (0:ℝ) < 1+a := by positivity
  have ib : (0:ℝ) < 1+b := by positivity
  by_cases ab : 1 ≤ a*b
  · rw [min_eq_left ab]
    field_simp
    linarith only [ab]
  rw [min_eq_right (le_of_not_ge ab)]
  have e := mul_nonneg (sub_nonneg.mpr (le_of_not_ge ab)) (show 0 ≤ a+b+a*b by positivity)
  field_simp
  linarith only [e]

/-- A finite certificate for a decreasing chain, after dropping all steps
whose parameter exceeds R. P is the product of the parameters retained,
and C is the sum of the corresponding exponential upper bounds. -/
structure Account (R : ℝ) (h : ℕ) (P C : ℝ) : Prop where
  nonneg : 0 ≤ P
  cap : P ≤ R^h
  raw : C ≤ h
  first : 1 ≤ h → C + P/(1+P) ≤ h
  pair : 2 ≤ h → C + min 1 P ≤ h

theorem initial (R : ℝ) : Account R 0 1 0 := by
  constructor <;> simp

theorem Account.next {R P C a : ℝ} {h : ℕ} (q : Account R h P C)
    (ha : 0 ≤ a) (ar : a ≤ R) : Account R (h+1) (a*P) (C+ticket a) := by
  have hp := q.nonneg
  have hR := ha.trans ar
  have loss : ticket a + a/(1+a) ≤ 1 := by
    refine (add_le_add_left (ticket_rational ha) _).trans ?_
    rw [← add_div, div_self (by positivity)]
  have raw := q.raw
  have weak : ticket a ≤ 1 := by
    linarith only [loss,show 0 ≤ a/(1+a) by positivity]
  have strong (pos : 1 ≤ h) : C+ticket a + min 1 (a*P) ≤ (h:ℝ)+1 := by
    linarith only [q.first pos,two_savings ha hp,loss]
  refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
  · rw [pow_succ']
    exact mul_le_mul ar q.cap hp hR
  · push_cast
    exact add_le_add raw weak
  · intro _
    push_cast
    by_cases pos : 1 ≤ h
    · have le : a*P/(1+a*P) ≤ min 1 (a*P) := by
        apply le_min
        · rw [div_le_iff₀ (by positivity)]
          linarith
        exact div_le_self (by positivity) (by linarith [mul_nonneg ha hp])
      exact (add_le_add_right le _).trans (strong pos)
    have zero : h = 0 := by omega
    have up := q.cap
    rw [zero,pow_zero] at up
    have le : a*P/(1+a*P) ≤ a/(1+a) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_le_of_le_one_right ha up]
    linarith only [raw,loss,le]
  · intro hyp
    push_cast
    exact strong (by omega)

end Play
end Cerny195
