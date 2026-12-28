/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Bound125

/-!
# A signed combination of words routing mass into a single difference
-/

@[expose] public section

noncomputable section

namespace Cerny125

open Finset Cerny104 Cerny105 Cerny123 Cerny124 Cerny110

variable {Q A : Type*} [Fintype Q] [DecidableEq Q]
    {δ : A → Q → Q} {x y z : Q} {u v w : List A}
    {f g d : Q → ℝ} {a b c h k L M R t s : ℝ}

variable {I : Type*} {S : Finset I} {U : I → List A} {a' : I → ℝ}
    {p q : Q} {b' : Q → ℝ}

/-- An identity of rows, tested against all functions on the output set. -/
structure Routes (δ : A → Q → Q) (S : Finset I) (a : I → ℝ)
    (U : I → List A) (b : Q → ℝ) (p q : Q) : Prop where
  nn : 0 ≤ b
  reaches : ∃ x, 1 ≤ b x
  rule : ∀ x, ∀ F : Q → ℝ, ∑ i ∈ S, a i * F (run δ (U i) x) = b x * (F p - F q)

omit [Fintype Q] [DecidableEq Q] in
theorem Routes.center (D : Routes δ S a' U b' p q) : ∑ i ∈ S, a' i = 0 := by
  simpa using D.rule p (fun _ ↦ 1)

theorem Routes.test (D : Routes δ S a' U b' p q) (f : Q → ℝ) (w v u : List A) (x : Q) :
    (∑ i ∈ S, a' i * act δ (((w++U i)++v)++u) f x) =
      (∑ z, f z * b' (run δ w z)) *
        ((if run δ u (run δ v p) = x then 1 else 0) -
        (if run δ u (run δ v q) = x then 1 else 0)) := by
  simp only [act_apply,run_cat,Function.comp_apply,mul_sum]
  rw [sum_comm,sum_mul]
  apply sum_congr rfl
  intro z _
  let F (j : Q) : ℝ := if run δ u (run δ v j) = x then 1 else 0
  change _ = f z * b' (run δ w z) * (F p-F q)
  rw [mul_assoc,← D.rule, mul_sum]
  apply sum_congr rfl
  intro i _
  unfold F
  split
  · ring
  ring

theorem Routes.detect {P d : I → ℝ} (D : Routes δ S (fun i ↦ P i * d i) U b' p q)
    (nn : 0 ≤ f) (hz : h ≤ f z) (heavy : 1 ≤ b' (run δ w z))
    (T : Finset (List A)) (split : ∀ C : Q → Prop, (∃ r, C r) → (∃ r, ¬ C r) →
      ∃ t ∈ T, ¬ (C (run δ t p) ↔ C (run δ t q))) :
    Detect δ f h T S (fun _ ↦ P) (fun _ ↦ d) (fun v i ↦ (w++U i)++v) := by
  intro u x m e
  obtain ⟨r,a⟩ := mem_mobile.mp m
  let C (j : Q) := run δ u j = x
  have l : ∃ j, C j := by
    by_contra b
    exact e.ne' (absent δ f fun m ↦ by
      obtain ⟨y,_,g⟩ := mem_go.mp m
      exact b ⟨y,g⟩)
  have o : ∃ j, ¬ C j := by
    refine ⟨run δ r z,fun g ↦ a (mem_go.mpr ⟨z,mem_univ _,?_⟩)⟩
    rw [run_cat]
    exact g
  obtain ⟨v,mv,g⟩ := split C l o
  refine ⟨v,mv,?_⟩
  rw [D.test,abs_mul]
  have j : |(if C (run δ v p) then (1:ℝ) else 0) -
      (if C (run δ v q) then 1 else 0)| = 1 := by
    by_cases cp : C (run δ v p) <;> by_cases cq : C (run δ v q) <;>
      simp_all only [ite_eq_left,ite_eq_right,not_true_eq_false,iff_false,
        iff_true,not_false_eq_true,sub_zero,zero_sub,abs_neg,abs_one]
  unfold C at j
  rw [j,mul_one]
  apply hz.trans
  apply le_trans _ (le_abs_self _)
  have y : f z ≤ f z * b' (run δ w z) := le_mul_of_one_le_right (nn z) heavy
  exact y.trans (single_le_sum (f:=fun i ↦ f i * b' (run δ w i))
    (fun i _ ↦ mul_nonneg (nn i) (D.nn _)) (mem_univ z))

end Cerny125
