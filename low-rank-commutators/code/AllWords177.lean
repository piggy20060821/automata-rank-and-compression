/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Columns177

/-!
# Controlling a projected comparison for every suffix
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

variable {K M : ℕ} {l : List A} {B : Finset Q}

open Function

theorem Silent.one_column (s : Silent δ v y f x r e) (hr : 0 < r)
    (hu : r < 1) (hm : 0 < M) (le : K*l.length ≤ M) (small : B.card ≤ K)
    (cover : ∀ z ∉ B, z ∈ periodicPts (run δ l))
    (lu : u.length ≤ Fintype.card Q) (lt : t.length ≤ Fintype.card Q) :
    (meter B (act δ u f)
      (deltaMap B (clock (run δ l) K) (atCut δ (t++v) y)))^2 *
        ((r^(4*M*Fintype.card Q))^2 * (1-r^2)) ≤ 4*e^2 := by
  have fixed (z : Q) (hz : z ∉ B) : clock (run δ l) K z = z := clock_fixes K (cover z hz)
  rw [cost_formula fixed, ← act_cat, ← List.append_assoc, sub_sq_comm]
  have h := s.block hr hu hm le small cover u t
  rw [mul_pow, ← pow_mul r M, mul_comm (_^2) ((_ - _)^2), mul_assoc] at h
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have dur : M * (2 * (∑ d ∈ periods (run δ l),d) + u.length + t.length) ≤
      4*M*Fintype.card Q := by
    rw [Nat.mul_comm 4 M, Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have aux := periods_sum (run δ l)
    omega
  have pr := pow_le_pow_of_le_one hr.le hu.le dur
  have a : r^M ≤ r := (pow_le_pow_of_le_one hr.le hu.le hm).trans_eq (pow_one _)
  have b := pow_le_pow_left₀ (pow_nonneg hr.le _) a 2
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) pr 2) (sub_le_sub le_rfl b)
    (sub_nonneg.mpr (pow_le_one₀ hr.le hu.le)) (sq_nonneg _)

/-- The length of t disappears. The only use of t is through its true
indicator column, whose projected coordinates are ternary. -/
theorem Silent.all_columns (s : Silent δ v y f x r e) (hr : 0 < r)
    (hu : r < 1) (hm : 0 < M) (le : K*l.length ≤ M) (small : B.card ≤ K)
    (cover : ∀ z ∉ B, z ∈ periodicPts (run δ l)) (visible : ∃ z, run δ v z = y)
    (lu : u.length ≤ Fintype.card Q) (t : List A) :
    (act δ (u++t++v) f y - virtualAt δ (clock (run δ l) K) (act δ u f) (t++v) y)^2 *
      ((r^(4*M*Fintype.card Q))^2 * (1-r^2)) ≤ loss K * (4*e^2) := by
  have h := column_factor visible small (clock (run δ l) K) t (meter B (act δ u f))
    ((r^(4*M*Fintype.card Q))^2 * (1-r^2)) (4*e^2)
    (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (pow_le_one₀ hr.le hu.le)))
    (by positivity) (by
      rintro _ ⟨a,la,rfl⟩
      exact s.one_column hr hu hm le small cover lu la)
  rw [cost_formula (fun z hz ↦ clock_fixes K (cover z hz)), ← act_cat,
    ← List.append_assoc] at h
  exact h

#print axioms Silent.all_columns

end Cerny177.Waves
