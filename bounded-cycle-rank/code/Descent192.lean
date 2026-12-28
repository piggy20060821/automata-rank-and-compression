/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Doubling192

/-!
# Strict descent between a finite set of reference values
-/

@[expose] public section

noncomputable section

namespace Cerny192

open Finset
open scoped Classical

variable {I : Type*} [Fintype I] {n K L a : ℕ} {y : ℕ → ℝ}

/-- The running values decrease throughout the given interval. -/
theorem descent_le (drop : ∀ j < K, y (j + 1) < y j)
    {i j : ℕ} (ij : i ≤ j) (jk : j ≤ K) : y j ≤ y i := by
  induction j, ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (drop j jk).le.trans (ih (by omega))

/-- A full block has a reference value between its endpoint and its starting point.
Including only the lower endpoint prevents adjacent blocks from sharing a witness. -/
theorem descent_block (S : Finset ℝ) (W : I → ℝ) (X : ℕ → I → ℕ) (y : ℕ → ℝ)
    (bound : ∀ j ≤ K, ∀ i, X j i ≤ n)
    (read : ∀ j ≤ K, y j = ∑ i, W i * (X j i : ℝ))
    (drop : ∀ j < K, y (j + 1) < y j)
    (near : ∀ j < K, ∃ s ∈ S, y (j + 1) ≤ s ∧ s - y j ≤ y j - y (j + 1))
    (large : (L + 1) * (n * L + 1) ^ Fintype.card I < 2 ^ L)
    (room : a + L ≤ K) : ∃ s ∈ S, y (a + L) ≤ s ∧ s < y a := by
  have lp : 0 < L := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at large
  let T := S.filter (fun s ↦ y (a + L) ≤ s)
  have live : T.Nonempty := by
    obtain ⟨s, hs, lo, _⟩ := near a (by omega)
    exact ⟨s, mem_filter.mpr ⟨hs, (descent_le drop (by omega) room).trans lo⟩⟩
  let s := T.min' live
  have hs : s ∈ S ∧ y (a + L) ≤ s := mem_filter.mp (T.min'_mem live)
  refine ⟨s, hs.1, hs.2, ?_⟩
  by_contra! high
  let v := fun j ↦ s - y (a + 1 + j)
  apply large.not_ge
  refine doubling_count (fun i ↦ -W i) (fun j ↦ X (a + 1 + j)) (-s) v ?_ ?_ ?_ ?_
  · exact fun j hj ↦ bound _ (by omega)
  · intro j hj
    dsimp only [v]
    rw [read _ (by omega)]
    simp only [neg_mul, sum_neg_distrib]
    linarith
  · intro j hj
    have lower : y (a + 1 + j) ≤ y (a + 1) := descent_le drop (by omega) (by omega)
    exact sub_pos.mpr ((lower.trans_lt (drop a (by omega))).trans_le high)
  · intro j hj
    obtain ⟨z, hz, lo, hi⟩ := near (a + 1 + j) (by omega)
    have mem : z ∈ T := mem_filter.mpr ⟨hz, (descent_le drop (by omega) room).trans lo⟩
    have least : s ≤ z := T.min'_le z mem
    dsimp only [v]
    rw [← Nat.add_assoc (a + 1) j 1]
    linarith

/-- Distinct consecutive half-open blocks need distinct reference values. -/
theorem marked_blocks (S : Finset ℝ) (y : ℕ → ℝ)
    (drop : ∀ j < K, y (j + 1) < y j)
    (marks : ∀ a, a + L ≤ K → ∃ s ∈ S, y (a + L) ≤ s ∧ s < y a) :
    K < (S.card + 1) * L := by
  by_contra! room
  have fits (i : Fin (S.card + 1)) : i.val * L + L ≤ K := by
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right L i.isLt).trans room
  choose p inside bounds using fun i ↦ marks _ (fits i)
  have ordered (i j : Fin (S.card + 1)) (lt : i.val < j.val) : p j < p i := by
    have ends : i.val * L + L ≤ j.val * L := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right L lt
    exact (bounds j).2.trans_le ((descent_le drop ends
      (le_trans (Nat.le_add_right _ _) (fits j))).trans (bounds i).1)
  let f : Fin (S.card + 1) → ↥S := fun i ↦ ⟨p i, inside i⟩
  have inj : Function.Injective f := by
    intro i j eq
    have eq' : p i = p j := congrArg Subtype.val eq
    rcases lt_trichotomy i.val j.val with lt|same|lt
    · exact ((ordered i j lt).ne eq'.symm).elim
    · exact Fin.ext same
    · exact ((ordered j i lt).ne eq').elim
  have absurd := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin, Fintype.card_coe] at absurd
  omega

/-- An affine reading cannot drop for a full block at every reference value and one
additional full block, provided each step admits the displayed one-sided estimate. -/
theorem descent_count (S : Finset ℝ) (W : I → ℝ) (X : ℕ → I → ℕ) (y : ℕ → ℝ)
    (bound : ∀ j ≤ K, ∀ i, X j i ≤ n)
    (read : ∀ j ≤ K, y j = ∑ i, W i * (X j i : ℝ))
    (drop : ∀ j < K, y (j + 1) < y j)
    (near : ∀ j < K, ∃ s ∈ S, y (j + 1) ≤ s ∧ s - y j ≤ y j - y (j + 1))
    (large : (L + 1) * (n * L + 1) ^ Fintype.card I < 2 ^ L) :
    K < (S.card + 1) * L :=
  marked_blocks S y drop fun _ h ↦ descent_block S W X y bound read drop near large h

end Cerny192
