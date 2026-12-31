/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Image177

/-!
# One-sided differences after a virtual periodic projection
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

/-- The set seen through h properly contains the set seen through l. -/
def More (δ : A → Q → Q) (s : List A) (y : Q) (h l : Q → Q) :=
  (∀ i, run δ s (l i) = y → run δ s (h i) = y) ∧
    ∃ i, run δ s (h i) = y ∧ run δ s (l i) ≠ y

theorem route (sc : TransitiveAction δ) (nn : 0 ≤ f)
    (mass_floor : β * Fintype.card Q ≤ mass f) (i : Q) :
    ∃ u, u.length ≤ Fintype.card Q ∧ β ≤ act δ u f i := by
  have find : ∃ z, β ≤ f z := by
    by_contra! m
    have a : mass f < ∑ _x : Q, β :=
      sum_lt_sum_of_nonempty ⟨i,mem_univ _⟩ (fun x _ ↦ m x)
    rw [sum_const, nsmul_eq_mul, card_univ] at a
    linarith
  obtain ⟨z,hz⟩ := find
  obtain ⟨u,hu,p⟩ := sc.short z i
  refine ⟨u,by omega,hz.trans ?_⟩
  rw [act_apply]
  have q := single_le_sum (s := univ) (f := fun x ↦ if run δ u x = i then f x else 0)
    (fun x _ ↦ by split; exact nn x; exact le_rfl) (mem_univ z)
  rw [ite_eq_left p] at q
  exact q

theorem More.damage {l : Q → Q} (m : More δ t y h l) (sc : TransitiveAction δ)
    (nn : 0 ≤ f) (mass_floor : β * Fintype.card Q ≤ mass f) :
    ∃ u, u.length ≤ Fintype.card Q ∧
      β ≤ virtualAt δ h (act δ u f) t y - virtualAt δ l (act δ u f) t y := by
  obtain ⟨incl,i,hi,li⟩ := m
  obtain ⟨u,hu,hit⟩ := route sc nn mass_floor i
  let F (a : Q → Q) (z : Q) := if run δ t (a z) = y then act δ u f z else 0
  have pos (z : Q) : 0 ≤ F h z - F l z := by
    by_cases b : run δ t (l z) = y
    · simp [F,b,incl z b]
    simp only [F,ite_eq_right b,sub_zero]
    split
    · exact act_nonneg δ u nn z
    exact le_rfl
  refine ⟨u,hu,hit.trans ?_⟩
  unfold virtualAt
  rw [← sum_sub_distrib]
  have q := single_le_sum (s := univ) (f := fun z ↦ F h z - F l z)
    (fun z _ ↦ pos z) (mem_univ i)
  exact (show act δ u f i = F h i - F l i by simp [F,hi,li]).le.trans q

theorem actual_is (δ : A → Q → Q) (u v w t : List A) (f : Q → ℝ) (y : Q) :
    virtualAt δ (run δ w) (act δ u f) (t++v) y = act δ (u++w++t++v) f y := by
  simp only [List.append_assoc]
  rw [act_cat, act_apply]
  simp only [virtualAt, run_cat, Function.comp_apply]

theorem Copies.detect (c : Copies δ w b P h) (sc : TransitiveAction δ)
    (nn : 0 ≤ f) (pb : 0 ≤ β) (mass_floor : β * Fintype.card Q ≤ mass f)
    (s : Silent δ v y f x r e) (hr : 0 < r) (hu : r < 1)
    (le : t.length ≤ L) (cmp : More δ (t++v) y h (run δ w) ∨
      More δ (t++v) y (run δ w) h) :
    β^2 * (1-r^2) * (r^(2*(∑ d ∈ P,d) + Fintype.card Q + L + w.length))^2 ≤ 4*e^2 := by
  have proof : ∃ u, u.length ≤ Fintype.card Q ∧
      β ≤ |virtualAt δ h (act δ u f) (t++v) y - act δ (u++w++t++v) f y| := by
    rcases cmp with m|m
    · obtain ⟨u,hu,p⟩ := m.damage sc nn mass_floor
      rw [actual_is] at p
      exact ⟨u,hu,p.trans (le_abs_self _)⟩
    · obtain ⟨u,hu,p⟩ := m.damage sc nn mass_floor
      rw [actual_is] at p
      refine ⟨u,hu,?_⟩
      rw [abs_sub_comm]
      exact p.trans (le_abs_self _)
  obtain ⟨u,lu,p⟩ := proof
  have hit := c.weighted s hr hu u t
  apply le_trans _ hit
  rw [mul_right_comm, mul_pow _ (_ - _), mul_comm (β^2)]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (pow_le_one₀ hr.le hu.le))
  apply mul_le_mul _ _ (sq_nonneg _) (sq_nonneg _)
  · exact pow_le_pow_left₀ (by positivity) (pow_le_pow_of_le_one hr.le hu.le (by omega)) _
  · exact sq_le_sq.mpr ((abs_of_nonneg pb).le.trans p)

#print axioms Copies.detect

end Cerny177.Waves
