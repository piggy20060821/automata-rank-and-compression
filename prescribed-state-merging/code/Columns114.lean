/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Rows105
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Bivariate coefficient rows for the Frankl–Pin bound
-/

@[expose] public section

noncomputable section

namespace Cerny114

open Finset



/- The coordinate realization below is the one used for the earlier
ChargedRows and ThreeFinish certificates, with narrower module imports. -/
open Polynomial
variable {Q K : Type*} [Field K] [DecidableEq Q] [Fintype Q]

/-- Coordinates use only the upper triangular half of the symmetric coefficient array. -/
abbrev Coord (m : ℕ) := {ij : Fin (m+1) × Fin (m+1) // ij.1 ≤ ij.2}

private def coord {m : ℕ} (i j : Fin (m+1)) : Coord m :=
  ⟨(min i j, max i j), le_trans (min_le_left _ _) (le_max_left _ _)⟩

private noncomputable def poly (t : Q → K) (T : Finset Q) : Polynomial K :=
  ∏ q ∈ Tᶜ, (X - C (t q))

/-- Coefficient vector of p(X)p(Y), where p has the missing points as roots. -/
private noncomputable def coeffRow (m : ℕ) (t : Q → K) (T : Finset Q) (z : Coord m) : K :=
  (poly t T).coeff z.1.1.val * (poly t T).coeff z.1.2.val

private theorem unsort (m : ℕ) (t : Q → K) (T : Finset Q) (i j : Fin (m+1)) :
    coeffRow m t T (coord i j) = (poly t T).coeff i.val * (poly t T).coeff j.val := by
  rcases le_total i j with h | h
  · simp [coeffRow, coord, min_eq_left h, max_eq_right h]
  · simp [coeffRow, coord, min_eq_right h, max_eq_left h, mul_comm]

private noncomputable def evalPair (m : ℕ) (x y : K) : (Coord m → K) →ₗ[K] K where
  toFun f := ∑ i, ∑ j, f (coord i j) * (x ^ i.val * y ^ j.val)
  map_add' f g := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.mul_sum, mul_assoc]

private theorem evalRow (m : ℕ) (t : Q → K) (T : Finset Q) (ht : Tᶜ.card = m)
    (x y : Q) : evalPair m (t x) (t y) (coeffRow m t T) =
      (poly t T).eval (t x) * (poly t T).eval (t y) := by
  have deg : (poly t T).natDegree < m+1 := by simp [poly, ht]
  simp only [evalPair, LinearMap.coe_mk, AddHom.coe_mk, unsort]
  rw [Polynomial.eval_eq_sum_range' deg, Polynomial.eval_eq_sum_range' deg]
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem evalPoly_ne (t : Q → K) (hinj : Function.Injective t) (T : Finset Q)
    (x : Q) : (poly t T).eval (t x) ≠ 0 ↔ x ∈ T := by
  classical
  simp only [poly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, ne_eq, Finset.prod_eq_zero_iff, Finset.mem_compl, sub_eq_zero,
    hinj.eq_iff]
  simp

private def columnEquiv (m : ℕ) :
    Coord m ≃ (j : Fin (m+1)) × Fin (j.val+1) where
  toFun p := ⟨p.1.2, ⟨p.1.1.val, Nat.lt_succ_of_le p.2⟩⟩
  invFun p := ⟨(⟨p.2.val, lt_of_le_of_lt (Nat.le_of_lt_succ p.2.isLt) p.1.isLt⟩,
                 p.1), Nat.le_of_lt_succ p.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_columns (m : ℕ) : Fintype.card (Coord m) = (m+2).choose 2 := by
  rw [Fintype.card_congr (columnEquiv m), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ j+1)]
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ (m+2) 1, Nat.choose_one_right]
    exact Nat.add_comm _ _


/-- One linear functional per unordered pair. -/
theorem detector (Q : Type*) [Fintype Q] [DecidableEq Q] (b : ℕ) :
    ∃ (row : Finset Q → Coord (Fintype.card Q-b) → ℚ)
      (read : Finset Q → (Coord (Fintype.card Q-b) → ℚ) →ₗ[ℚ] ℚ),
      ∀ T : Finset Q, T.card=b → ∀ p : Finset Q, p.card=2 →
        (read p (row T)≠0 ↔ p⊆T) := by
  classical
  let e := Fintype.equivFin Q
  let t : Q → ℚ := fun q ↦ (e q).val
  have inj : Function.Injective t := by
    intro x y he
    apply e.injective
    apply Fin.ext
    change ((e x).val : ℚ) = ((e y).val : ℚ) at he
    exact_mod_cast he
  let m := Fintype.card Q-b
  let make (p : Finset Q) (c : p.card = 2) :
      {a : Q × Q // p = {a.1,a.2}} :=
    ⟨((card_eq_two.mp c).choose,(card_eq_two.mp c).choose_spec.choose),
      (card_eq_two.mp c).choose_spec.choose_spec.2⟩
  let read (p : Finset Q) := if c : p.card=2 then
    evalPair m (t (make p c).val.1) (t (make p c).val.2) else 0
  refine ⟨coeffRow m t,read,?_⟩
  intro T ct p cp
  have ht : Tᶜ.card = m := by simp [card_compl, ct, m]
  simp only [read,dite_eq_left cp,evalRow _ _ _ ht,mul_ne_zero_iff,evalPoly_ne t inj]
  conv_rhs => rw [(make p cp).property]
  rw [insert_subset_iff,singleton_subset_iff]

end Cerny114
