/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Last177

/-!
# A virtual test for one column agreeing after one genuine step
-/

@[expose] public section

noncomputable section

namespace Cerny177.Waves

open Finset
open scoped Classical

open Cerny104 Cerny105 Cerny110 Cerny123 Cerny124

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w t : List A} {b : A} {y z p q : Q} {f : Q → ℝ} {h : Q → Q} {P : Finset ℕ}
    {r e x β : ℝ} {L : ℕ}

open Function

theorem ret_signal (δ : A → Q → Q) (b : A) (f : Q → ℝ) (s : List A) (y : Q) :
    Signal (periods (δ b)) (fun j ↦ virtualAt δ (ret (δ b)) f (List.replicate j b ++ s) y) := by
  unfold virtualAt
  apply signals univ (fun z j ↦
    if run δ (List.replicate j b ++ s) (ret (δ b) z) = y then f z else 0)
  intro z _
  apply signal_of_repeat (mem_periods (ret_periodic (δ b) z))
  intro i
  rw [List.replicate_add, List.append_assoc, run_cat, comp_apply, reps, iterate_minimalPeriod]

theorem Gap.later (c : Gap δ b t v y) (u : List A) (f : Q → ℝ) (i : ℕ) :
    virtualAt δ (ret (δ b)) (act δ u f) (List.replicate (i+1) b ++ (t++v)) y =
      act δ (u ++ List.replicate (i+1) b ++ t ++ v) f y := by
  rw [List.append_assoc,List.append_assoc,act_cat,act_apply]
  apply sum_congr rfl
  intro z _
  have a := c.same ((δ b)^[i] z)

  simp only [run_cat,comp_apply,reps] at a ⊢
  rw [ret_comm (δ b) (i+1)]
  simp only [iterate_succ_apply']
  exact if_congr a.symm rfl rfl

/-- The projected sum admits the same discount as a single exposed branch
even when the number of transient states is unbounded. -/
theorem Gap.weighted (c : Gap δ b t v y) (s : Silent δ v y f x r e)
    (hr : 0 < r) (hu : r < 1) (u : List A) :
    (r^(2 * (∑ d ∈ periods (δ b), d) + u.length + t.length) *
      (virtualAt δ (ret (δ b)) (act δ u f) (t++v) y - act δ (u++t++v) f y))^2 *
        (1-r^2) ≤ 4*e^2 := by
  let j := u.length + t.length
  let z := act δ (u++t++v) f y
  let g (i : ℕ) :=
    (virtualAt δ (ret (δ b)) (act δ u f) (List.replicate i b ++ (t++v)) y - z)*r^j
  have per := mem_periods (ret_periodic (δ b) y)
  have calc_g : Signal (periods (δ b)) g :=
    ((ret_signal δ b (act δ u f) (t++v) y).sub (signal_const ⟨_,per⟩ z)).mul_const _
  have silent (i : ℕ) : |g (i+1)| * r^(i+1) ≤ 2*e := by
    unfold g z
    rw [abs_mul, abs_of_nonneg (pow_nonneg hr.le _), mul_assoc, ← pow_add, c.later]
    have q := s.pair hr hu.le (u++t) (u++List.replicate (i+1) b++t)
      (by simp only [List.length_append, List.length_replicate]; omega)
    rw [show j+(i+1) = (u++List.replicate (i+1) b++t).length by
      simp only [j, List.length_append, List.length_replicate]; omega]
    exact q
  have ht := calc_g.weighted (positive_periods _) hr hu silent
  simp only [g,z,j,List.replicate_zero,List.nil_append,pow_add] at ht
  simp only [pow_add]
  convert ht using 1 <;> ring

#print axioms Gap.weighted

end Cerny177.Waves
