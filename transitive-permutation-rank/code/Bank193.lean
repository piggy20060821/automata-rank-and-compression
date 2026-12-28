/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import ActiveTests193

/-!
# Old and new contributions as disjoint inverse images
-/

@[expose] public section

noncomputable section

namespace Cerny193.Activity

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny150
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F : Finset Q} {u v w : List A}
    {n m k j t H L B J K T G N C : ℕ}
    {I : Type*} {P R Z : Finset I} {p : I → ℝ} {W : I → List A} {M : I → Finset Q}


/-- Indices of tests with strictly positive integer gain. -/
def active (δ : A → Q → Q) (k : ℕ) (M : I → Finset Q)
    (P : Finset I) (u : List A) : Finset I :=
  P.filter fun i ↦ 0 < extra δ k M u i

/-- The present union of the tests indexed by Z. -/
def bank (δ : A → Q → Q) (M : I → Finset Q) (Z : Finset I) (u : List A) : Finset Q :=
  Z.biUnion fun i ↦ inv δ (M i) u

theorem active_sub : active δ k M P u ⊆ P := filter_subset _ _

theorem active_small :
    (active δ k M P u).card ≤ score δ k M P u := by
  have h : (active δ k M P u).card ≤ score δ k M (active δ k M P u) u := by
    unfold score
    simpa using sum_le_sum (s:=active δ k M P u) fun i hi ↦
      show 1 ≤ extra δ k M u i from (mem_filter.mp hi).2
  exact h.trans (sum_le_sum_of_subset_of_nonneg active_sub (fun _ _ _ ↦ Nat.zero_le _))

theorem idle_zero : score δ k M (P \ active δ k M P u) u = 0 := by
  apply sum_eq_zero
  intro i hi
  have z := mem_sdiff.mp hi
  exact Nat.eq_zero_of_not_pos fun h ↦ z.2 (mem_filter.mpr ⟨z.1,h⟩)

theorem bank_card (u v : List A) (pair : (Z : Set I).PairwiseDisjoint M) :
    (inv δ (bank δ M Z u) v).card =
      ∑ i ∈ Z, (inv δ (M i) (v++u)).card := by
  have eq : inv δ (bank δ M Z u) v =
      Z.biUnion fun i ↦ inv δ (M i) (v++u) := by
    ext x
    simp only [Cerny149.mem_inv,bank,mem_biUnion,run_cat,Function.comp_apply]
  rw [eq]
  apply card_biUnion
  intro i hi j hj ne
  exact disjoint_left.mpr fun _ xi xj ↦
    disjoint_left.mp (pair hi hj ne) (Cerny149.mem_inv.mp xi) (Cerny149.mem_inv.mp xj)

/-- For a fixed partition into old and new indices, the old contribution is
exactly the inverse size of one set less the old baseline. -/
theorem score_split (pair : (P : Set I).PairwiseDisjoint M) (sub : Z ⊆ P)
    (safe : ∀ i, k ≤ (inv δ (M i) (v++u)).card) :
    score δ k M P (v++u) + Z.card*k =
      (inv δ (bank δ M Z u) v).card + score δ k M (P \ Z) (v++u) := by
  have disj : (Z : Set I).PairwiseDisjoint M :=
    fun _ hi _ hj ne ↦ pair (sub hi) (sub hj) ne
  rw [bank_card u v disj]
  unfold score
  rw [← sum_sdiff sub,add_assoc,add_comm (∑ i ∈ P \ Z, _)]
  congr 1
  rw [← smul_eq_mul,← sum_const,← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (safe i)

/-- At the cut itself all the gain is carried by the active set. -/
theorem score_now (pair : (P : Set I).PairwiseDisjoint M)
    (safe : ∀ i, k ≤ (inv δ (M i) u).card) :
    score δ k M P u + (active δ k M P u).card*k =
      (bank δ M (active δ k M P u) u).card := by
  have eq := score_split (δ:=δ) (k:=k) (u:=u) (v:=[]) pair
    (active_sub (δ:=δ) (k:=k) (M:=M) (u:=u)) (by simpa using safe)
  simpa only [List.nil_append,inv_nil,idle_zero,add_zero] using eq

end Cerny193.Activity
