/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Route203
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Sparse tests selected by the first loss time

The test family is chosen before its completion costs are known. The final witness
is a physical word from each starting support.
-/

@[expose] public section

namespace Cerny203.Wide

open Finset

variable {X Q A : Type*}

/-- A residue of least occupancy. -/
theorem light_residue (T : Finset X) (h : X → ℕ) (L : ℕ) (pos : 0 < L) :
    ∃ a < L, (T.filter fun x ↦ h x % L = a).card ≤ T.card / L := by
  let c (a : ℕ) := (T.filter fun x ↦ h x % L = a).card
  have count : ∑ a ∈ range L, c a = T.card := by
    unfold c
    rw [sum_card_fiberwise_eq_card_filter (g := fun x ↦ h x % L),
      filter_true_of_mem (fun x _ ↦ mem_range.mpr (Nat.mod_lt (h x) pos))]
  obtain ⟨a, ha, small⟩ := exists_min_image (range L) c (nonempty_range_iff.mpr pos.ne')
  refine ⟨a, mem_range.mp ha, (Nat.le_div_iff_mul_le pos).mpr ?_⟩
  change c a * L ≤ T.card
  calc
    c a * L = ∑ _ ∈ range L, c a := by rw [sum_const_nat (fun _ _ ↦ rfl), card_range, mul_comm]
    _ ≤ ∑ i ∈ range L, c i := sum_le_sum small
    _ = T.card := count

/-- A positive remaining price of any requested residue, after fewer than L steps. -/
theorem recent_residue {h L a : ℕ} (pos : 0 < L) (ha : a < L) (hl : L ≤ h) :
    ∃ j, 0 < j ∧ j ≤ h ∧ h - j < L ∧ j % L = a := by
  have decomp := Nat.div_add_mod h L
  have rem := Nat.mod_lt h pos
  have times := Nat.le_mul_of_pos_right L (Nat.div_pos hl pos)
  by_cases lo : a ≤ h % L
  · exact ⟨L * (h / L) + a, by omega, by omega, by omega,
      by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha]⟩
  · refine ⟨L * (h / L - 1) + a, ?_, ?_, ?_, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha]⟩
    all_goals rw [Nat.mul_sub_left_distrib, mul_one]; omega

variable [DecidableEq Q] {F : A → Q → Q} {S : Finset Q} {v w : List A}

theorem Short.equal (a : Short F S v) (b : Short F S w) : v.length = w.length :=
  (a.least w b.loss).antisymm (b.least v a.loss)

/-- A family comprising at most one L-th of T suffices to control all of T up to
L-1 extra keys and the price U of a continuation after one loss. -/
theorem sparse_tests (F : A → Q → Q) (T : Finset (Finset Q)) (h : Finset Q → ℕ)
    (cost : ∀ S ∈ T, ∃ v : List A, Short F S v ∧ v.length = h S)
    (closed : ∀ S ∈ T, ∀ u : List A, (move F S u).card = S.card → move F S u ∈ T)
    (L : ℕ) (pos : 0 < L) :
    ∃ C : Finset (Finset Q), C ⊆ T ∧ C.card ≤ T.card / L ∧
      ∀ (goal : Finset Q → Prop) (U K : ℕ),
      (∀ S ∈ T, ∀ v : List A, Short F S v →
        ∃ z : List A, z.length ≤ U ∧ goal (move F (move F S v) z)) →
      (∀ S ∈ C, ∃ z : List A, z.length ≤ K ∧ goal (move F S z)) →
      ∀ S ∈ T, ∃ z : List A, z.length ≤ max U K + L - 1 ∧ goal (move F S z) := by
  obtain ⟨a, ha, small⟩ := light_residue T h L pos
  refine ⟨T.filter (fun S ↦ h S % L = a), filter_subset _ _, small, ?_⟩
  intro goal U K after tests S hs
  obtain ⟨v, first, _⟩ := cost S hs
  by_cases hl : L ≤ v.length
  · obtain ⟨j, hj, lj, near, modj⟩ := recent_residue pos ha hl
    have mem := closed S hs _ (slot_size first hj)
    obtain ⟨w, sh, len⟩ := cost _ mem
    have rem : h (slot F S v j) = j := by
      have same := sh.equal (first.suffix hj)
      rw [List.length_drop] at same
      change w.length = h (slot F S v j) at len
      omega
    have selected : slot F S v j ∈ T.filter (fun R ↦ h R % L = a) :=
      mem_filter.mpr ⟨mem, by rw [rem, modj]⟩
    obtain ⟨z, pay, hz⟩ := tests _ selected
    refine ⟨v.take (v.length - j) ++ z, ?_, ?_⟩
    · rw [List.length_append, List.length_take]
      omega
    · rw [move_append]
      exact hz
  · obtain ⟨z, pay, hz⟩ := after S hs v first
    exact ⟨v ++ z, by rw [List.length_append]; omega, by rw [move_append]; exact hz⟩

#print axioms light_residue
#print axioms recent_residue
#print axioms sparse_tests

end Cerny203.Wide
