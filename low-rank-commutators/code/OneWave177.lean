/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import GapPulse177

/-!
# One missing state, without any bound on the depth of its tail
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

variable {n H : ℕ}

theorem one_missing (defect : Fintype.card Q ≤ (out δ [b]).card+1)
    (i j : Q) (miss_i : ∀ z, δ b z ≠ i) (miss_j : ∀ z, δ b z ≠ j) : i = j := by
  classical
  let X := out δ [b]
  have sm : (univ \ X).card ≤ 1 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    unfold X
    omega
  have mem (k : Q) (h : ∀ z, δ b z ≠ k) : k ∈ univ \ X := by
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro m
    obtain ⟨z,_,hz⟩ := mem_go.mp m
    exact h z hz
  exact card_le_one.mp sm _ (mem _ miss_i) _ (mem _ miss_j)

theorem Gap.detect_one (c : Gap δ b t v y)
    (few : ∀ i j, (∀ z, δ b z ≠ i) → (∀ z, δ b z ≠ j) → i = j)
    (sc : TransitiveAction δ) (nn : 0 ≤ f) (mass_floor : β * Fintype.card Q ≤ mass f) :
    ∃ u : List A, u.length ≤ Fintype.card Q ∧
      β ≤ |virtualAt δ (ret (δ b)) (act δ u f) (t++v) y - act δ (u++t++v) f y| := by
  obtain ⟨i,hi⟩ := c.some_diff
  have outside (z : Q) : δ b z ≠ i := by
    intro eq
    exact hi (by rw [← eq]; exact c.same z)
  obtain ⟨u,hu,hit⟩ := route sc nn mass_floor i
  refine ⟨u,hu,hit.trans ?_⟩
  rw [List.append_assoc, act_cat, act_apply δ (t++v), virtualAt,
    ← sum_sub_distrib, sum_eq_single_of_mem i (mem_univ i)]
  · by_cases a : run δ (t++v) i = y
    · have qa : run δ (t++v) (ret (δ b) i) ≠ y := fun q ↦ hi (iff_of_true a q)
      simp [a,qa,abs_of_nonneg (act_nonneg δ u nn i)]
    have qa : run δ (t++v) (ret (δ b) i) = y := by
      by_contra neg
      exact hi (iff_of_false a neg)
    simp [a,qa,abs_of_nonneg (act_nonneg δ u nn i)]
  intro j _ ne
  have inside : ∃ z, δ b z = j := by
    by_contra! none
    exact ne (few j i none outside)
  obtain ⟨z,rfl⟩ := inside
  rw [if_congr (c.same z).symm rfl rfl,sub_self]

/-- The cut-specific version needs no pair graph condition. -/
theorem Gap.one_scale (c : Gap δ b t v y)
    (few : ∀ i j, (∀ z, δ b z ≠ i) → (∀ z, δ b z ≠ j) → i = j)
    (lt : t.length ≤ 2*Fintype.card Q) (sc : TransitiveAction δ)
    (nn : 0 ≤ f) (pb : 0 ≤ β) (mass_floor : β * Fintype.card Q ≤ mass f)
    (s : Silent δ v y f x (1 - 1/(2*H*n:ℝ)) e)
    (size : Fintype.card Q = n) (pos : 0 < n) (budget : 5 ≤ H) :
    β^2 ≤ 32*H*n*e^2 := by
  have ph : 1 ≤ H := by omega
  obtain ⟨hr,hu⟩ := good_discount pos ph
  obtain ⟨u,lu,hit⟩ := c.detect_one few sc nn mass_floor
  let L := 2*(∑ d ∈ periods (δ b),d) + u.length + t.length
  have cost : L ≤ H*n := by
    have q := periods_sum (δ b)
    apply le_trans _ (Nat.mul_le_mul_right n budget)
    unfold L
    omega
  apply rational_price pos ph cost
  apply le_trans _ (c.weighted s hr hu u)
  rw [mul_right_comm,mul_pow _ (_-_),mul_comm (β^2)]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (pow_le_one₀ hr.le hu.le))
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact sq_le_sq.mpr ((abs_of_nonneg pb).le.trans hit)

theorem one_scale (sc : TransitiveAction δ) (nn : 0 ≤ f) (pb : 0 ≤ β)
    (mass_floor : β * Fintype.card Q ≤ mass f)
    (s : Silent δ v y f x (1 - 1/(2*H*n:ℝ)) e)
    (live : ∃ z, run δ (t++v) z = y) (dark : ∀ z, run δ ([b]++t++v) z ≠ y)
    (few : ∀ i j, (∀ z, δ b z ≠ i) → (∀ z, δ b z ≠ j) → i = j)
    (size : Fintype.card Q = n) (pos : 0 < n) (budget : 5 ≤ H) :
    β^2 ≤ 32*H*n*e^2 := by
  obtain ⟨a,la,c⟩ := avoid_gap live dark
  exact c.one_scale few la sc nn pb mass_floor s size pos budget

/-- All letters have defect at most one. Acyclic chains may be arbitrarily long. -/
theorem defect_scale (sc : TransitiveAction δ) (nn : 0 ≤ f) (pb : 0 ≤ β)
    (mass_floor : β * Fintype.card Q ≤ mass f)
    (s : Silent δ v y f x (1 - 1/(2*H*n:ℝ)) e)
    (visible : ∃ z, run δ v z = y) (gone : y ∈ mobile δ v)
    (small : ∀ b : A, Fintype.card Q ≤ (out δ [b]).card+1)
    (size : Fintype.card Q = n) (pos : 0 < n) (budget : 5 ≤ H) :
    β^2 ≤ 32*H*n*e^2 := by
  obtain ⟨b,t,live,dark⟩ := deletion visible gone
  exact one_scale sc nn pb mass_floor s live dark (one_missing (small b)) size pos budget

#print axioms Gap.one_scale
#print axioms one_scale
#print axioms defect_scale

end Cerny177.Waves
