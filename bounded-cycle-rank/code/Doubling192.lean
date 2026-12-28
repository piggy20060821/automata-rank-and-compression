/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

/-!
# A denominator-free count for doubling affine readings

Positive readings, each at least twice its predecessor, have distinct subset sums.
For integer input coordinates each sum is determined by the size of the subset and
its coordinate totals, even for real weights and an arbitrary real offset.
-/

@[expose] public section

noncomputable section

namespace Cerny192

open Finset
open scoped Classical

variable {I : Type*} [Fintype I] {n L : ℕ} {v : ℕ → ℝ}

/-- A doubling reading exceeds the sum of all preceding readings. -/
theorem doubling_prefix (pos : ∀ j < L, 0 < v j)
    (step : ∀ j, j + 1 < L → 2 * v j ≤ v (j + 1)) (k : ℕ) (hk : k < L) :
    ∑ j ∈ range k, v j < v k := by
  induction k with
  | zero => simpa using pos 0 hk
  | succ k ih =>
    rw [sum_range_succ]
    exact (add_lt_add_left (ih (by omega)) (v k)).trans_le
      (by simpa [two_mul] using step k hk)

/-- Subsets with equal total readings coincide. -/
theorem doubling_unique (pos : ∀ j < L, 0 < v j)
    (step : ∀ j, j + 1 < L → 2 * v j ≤ v (j + 1))
    {k : ℕ} (hk : k ≤ L) {S T : Finset ℕ} (hs : S ⊆ range k) (ht : T ⊆ range k)
    (eq : ∑ j ∈ S, v j = ∑ j ∈ T, v j) : S = T := by
  induction k generalizing S T with
  | zero =>
    simp only [range_zero, subset_empty] at hs ht
    exact hs.trans ht.symm
  | succ k ih =>
    have sk : k < L := hk
    have smaller {A : Finset ℕ} (ha : A ⊆ range (k + 1)) (miss : k ∉ A) :
        A ⊆ range k := by
      intro j hj
      have hle := mem_range_succ_iff.mp (ha hj)
      exact mem_range.mpr (lt_of_le_of_ne hle fun h ↦ miss (h ▸ hj))
    have detects {A : Finset ℕ} (ha : A ⊆ range (k + 1)) :
        k ∈ A ↔ v k ≤ ∑ j ∈ A, v j := by
      constructor
      · intro ha'
        rw [← sum_erase_add _ _ ha']
        exact le_add_of_nonneg_left (sum_nonneg fun j hj ↦
          (pos j ((mem_range.mp (ha (mem_of_mem_erase hj))).trans_le hk)).le)
      · intro h
        by_contra miss
        have aux : ∑ j ∈ A, v j ≤ ∑ j ∈ range k, v j :=
          sum_le_sum_of_subset_of_nonneg (smaller ha miss) fun j hj _ ↦
            (pos j ((mem_range.mp hj).trans sk)).le
        exact (doubling_prefix pos step k sk).not_ge (h.trans aux)
    have same : k ∈ S ↔ k ∈ T := by rw [detects hs, detects ht, eq]
    by_cases inS : k ∈ S
    · have inT := same.mp inS
      have ez : S.erase k = T.erase k := by
        apply ih sk.le
        · exact smaller ((erase_subset k S).trans hs) (notMem_erase k S)
        · exact smaller ((erase_subset k T).trans ht) (notMem_erase k T)
        · exact add_right_cancel ((sum_erase_add S v inS).trans
            (eq.trans (sum_erase_add T v inT).symm))
      exact (insert_erase inS).symm.trans
        ((congrArg (insert k) ez).trans (insert_erase inT))
    · exact ih sk.le (smaller hs inS) (smaller ht (mt same.mpr inS)) eq

/-- Count via the total available mass per coordinate. -/
theorem doubling_total {M : ℕ} (W : I → ℝ) (X : ℕ → I → ℕ) (B : ℝ) (v : ℕ → ℝ)
    (budget : ∀ i, ∑ j ∈ range L, X j i ≤ M)
    (read : ∀ j < L, v j = (∑ i, W i * (X j i : ℝ)) - B)
    (pos : ∀ j < L, 0 < v j) (step : ∀ j, j + 1 < L → 2 * v j ≤ v (j + 1)) :
    2 ^ L ≤ (L + 1) * (M + 1) ^ Fintype.card I := by
  let key : ↥(range L).powerset → Fin (L + 1) × (I → Fin (M + 1)) := fun S ↦
    (⟨S.val.card, Nat.lt_succ_of_le ((card_le_card (mem_powerset.mp S.property)).trans
      (card_range L).le)⟩, fun i ↦
    ⟨∑ j ∈ S.val, X j i, Nat.lt_succ_of_le
      ((sum_le_sum_of_subset_of_nonneg (mem_powerset.mp S.property)
        (fun _ _ _ ↦ Nat.zero_le _)).trans (budget i))⟩)
  let unpack : Fin (L + 1) × (I → Fin (M + 1)) → ℝ := fun z ↦
    (∑ i, W i * (z.2 i).val) - z.1.val * B
  have recover (S : ↥(range L).powerset) : ∑ j ∈ S.val, v j = unpack (key S) := by
    have same : ∑ j ∈ S.val, v j =
        ∑ j ∈ S.val, ((∑ i, W i * (X j i : ℝ)) - B) :=
      sum_congr rfl fun j hj ↦ read j (mem_range.mp ((mem_powerset.mp S.property) hj))
    rw [same, sum_sub_distrib, sum_comm]
    simp only [unpack, key, sum_const, nsmul_eq_mul, Nat.cast_sum, mul_sum]
  have inj : Function.Injective key := by
    intro S T eq
    apply Subtype.ext
    exact doubling_unique pos step le_rfl (mem_powerset.mp S.property)
      (mem_powerset.mp T.property) ((recover S).trans
        ((congrArg unpack eq).trans (recover T).symm))
  simpa only [Fintype.card_coe, card_powerset, card_range, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fun] using Fintype.card_le_of_injective key inj

/-- A doubling chain of positive affine readings on the integer box from 0 to n. -/
theorem doubling_count (W : I → ℝ) (X : ℕ → I → ℕ) (B : ℝ) (v : ℕ → ℝ)
    (bound : ∀ j < L, ∀ i, X j i ≤ n)
    (read : ∀ j < L, v j = (∑ i, W i * (X j i : ℝ)) - B)
    (pos : ∀ j < L, 0 < v j) (step : ∀ j, j + 1 < L → 2 * v j ≤ v (j + 1)) :
    2 ^ L ≤ (L + 1) * (n * L + 1) ^ Fintype.card I := by
  refine doubling_total W X B v (fun i ↦ ?_) read pos step
  calc
    ∑ j ∈ range L, X j i ≤ ∑ _j ∈ range L, n :=
      sum_le_sum fun j hj ↦ bound j (mem_range.mp hj) i
    _ = n * L := by simp [Nat.mul_comm]

/-- Finite-index version of the same bound. -/
theorem doubling_fin (W : I → ℝ) (X : Fin L → I → ℕ) (B : ℝ) (v : Fin L → ℝ)
    (bound : ∀ j i, X j i ≤ n)
    (read : ∀ j, v j = (∑ i, W i * (X j i : ℝ)) - B)
    (pos : ∀ j, 0 < v j)
    (step : ∀ (j : ℕ) (hj : j + 1 < L), 2 * v ⟨j, by omega⟩ ≤ v ⟨j + 1, hj⟩) :
    2 ^ L ≤ (L + 1) * (n * L + 1) ^ Fintype.card I := by
  let Y : ℕ → I → ℕ := fun j ↦ if h : j < L then X ⟨j, h⟩ else 0
  let z : ℕ → ℝ := fun j ↦ if h : j < L then v ⟨j, h⟩ else 0
  apply doubling_count W Y B z
  · intro j hj i
    simpa only [Y, dite_eq_left hj] using bound ⟨j, hj⟩ i
  · intro j hj
    simpa only [Y, z, dite_eq_left hj] using read ⟨j, hj⟩
  · intro j hj
    simpa only [z, dite_eq_left hj] using pos ⟨j, hj⟩
  · intro j hj
    have lt : j < L := by omega
    simpa only [z, dite_eq_left hj, dite_eq_left lt] using step j hj

end Cerny192
