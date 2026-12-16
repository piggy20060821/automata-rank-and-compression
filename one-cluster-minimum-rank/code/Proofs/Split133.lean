/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import PencilExtension133

/-!
# Two diagonal blocks of a lower triangular matrix over the rationals
-/

@[expose] public section

noncomputable section

namespace Cerny133

open Matrix Polynomial Finset

variable {I : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I ℚ)
    (p : I → Prop) [DecidablePred p]

theorem split_char (h : ∀ i j, p i → ¬p j → M i j = 0) :
    M.charpoly = (M.toBlock p p).charpoly *
      (M.toBlock (fun i ↦ ¬p i) (fun i ↦ ¬p i)).charpoly := by
  let e := (Equiv.sumCompl p).symm
  have z : (reindex e e M).toBlocks₁₂ = 0 := by
    apply Matrix.ext
    intro i j
    exact h i.val j.val i.property j.property
  rw [← charpoly_reindex e M,← fromBlocks_toBlocks (reindex e e M),z,
    charpoly_fromBlocks_zero₁₂]
  rfl

theorem split_first (h : ∀ i j, p i → ¬p j → M i j = 0) (k : ℕ) :
    (M ^ k).toBlock p p = M.toBlock p p ^ k := by
  induction k with
  | zero =>
    ext i j : 1
    simp [one_apply,Subtype.ext_iff]
  | succ k ih =>
    rw [pow_succ',pow_succ',← ih]
    apply Matrix.ext
    intro i j
    rw [toBlock_apply,Matrix.mul_apply,Matrix.mul_apply,
      ← Fintype.sum_subtype_add_sum_subtype p]
    have z : ∑ l : {i // ¬p i}, M i.val l.val * (M^k) l.val j.val = 0 :=
      sum_eq_zero (fun l _ ↦ by rw [h _ _ i.property l.property,zero_mul])
    rw [z,add_zero]
    rfl

theorem split_last (h : ∀ i j, p i → ¬p j → M i j = 0) (k : ℕ) :
    (M ^ k).toBlock (fun i ↦ ¬p i) (fun i ↦ ¬p i) =
      M.toBlock (fun i ↦ ¬p i) (fun i ↦ ¬p i) ^ k := by
  induction k with
  | zero =>
    ext i j : 1
    simp [one_apply,Subtype.ext_iff]
  | succ k ih =>
    rw [pow_succ,pow_succ,← ih]
    apply Matrix.ext
    intro i j
    rw [toBlock_apply,Matrix.mul_apply,Matrix.mul_apply,
      ← Fintype.sum_subtype_add_sum_subtype p]
    have z : ∑ l : {i // p i}, (M^k) i.val l.val * M l.val j.val = 0 :=
      sum_eq_zero (fun l _ ↦ by rw [h _ _ l.property j.property,mul_zero])
    rw [z,zero_add]
    rfl

theorem nil_char (h : IsNilpotent M) : M.charpoly = X ^ Fintype.card I :=
  sub_eq_zero.mp (isNilpotent_iff_eq_zero.mp (isNilpotent_charpoly_sub_pow_of_isNilpotent h))

theorem cayley_entry (i j : I) :
    ∑ k ∈ range (Fintype.card I+1), M.charpoly.coeff k * (M^k) i j = 0 := by
  have c := M.aeval_self_charpoly
  rw [Polynomial.aeval_eq_sum_range,Matrix.charpoly_natDegree_eq_dim] at c
  have e := congrArg (fun B : Matrix I I ℚ ↦ B i j) c
  simpa only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply] using e

end Cerny133
