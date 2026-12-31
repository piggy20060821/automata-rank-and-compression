/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Short entry into the periodic part and payment for distinct periods
-/

@[expose] public section

noncomputable section

namespace Cerny177.Waves

open Finset
open scoped Classical


open Function

variable {Q : Type*} [Fintype Q] {g : Q → Q} {B : Finset Q} {K : ℕ} {x : Q}

def periods (g : Q → Q) :=
  (univ.filter (fun x ↦ x ∈ periodicPts g)).image (minimalPeriod g)

theorem mem_periods (hx : x ∈ periodicPts g) : minimalPeriod g x ∈ periods g :=
  mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _,hx⟩, rfl⟩

theorem positive_periods (g : Q → Q) (d : ℕ) (m : d ∈ periods g) : 0 < d := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp m
  exact minimalPeriod_pos_of_mem_periodicPts (mem_filter.mp hz).2

theorem periods_sum (g : Q → Q) : ∑ d ∈ periods g, d ≤ Fintype.card Q := by
  apply le_trans (b := ∑ d ∈ periods g, (univ.filter (fun x ↦ minimalPeriod g x = d)).card)
  · refine sum_le_sum fun d hd ↦ ?_
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    have cyc : x ∈ periodicPts g := (mem_filter.mp hx).2
    conv_lhs => rw [← card_range (minimalPeriod g x)]
    apply card_le_card_of_injOn (fun i ↦ g^[i] x)
    · exact fun i _ ↦ mem_filter.mpr ⟨mem_univ _,minimalPeriod_apply_iterate cyc i⟩
    · exact fun _ hi _ hj eq ↦ iterate_injOn_Iio_minimalPeriod
        (mem_range.mp hi) (mem_range.mp hj) eq
  rw [sum_card_fiberwise_eq_card_filter]
  exact (card_filter_le ..).trans_eq card_univ

omit [Fintype Q] in
theorem reaches_periodic (cover : ∀ x ∉ B, x ∈ periodicPts g) (small : B.card ≤ K)
    (x : Q) : g^[K] x ∈ periodicPts g := by
  by_contra bad
  have no (i : ℕ) (hi : i ≤ K) : g^[i] x ∉ periodicPts g := by
    rintro ⟨d,hd,h⟩
    apply bad
    have q := h.apply_iterate (K-i)
    rw [← iterate_add_apply, Nat.sub_add_cancel hi] at q
    exact mk_mem_periodicPts hd q
  have diff (i j : ℕ) (hi : i ≤ K) (lt : i < j) : g^[i] x ≠ g^[j] x := by
    intro eq
    apply no i hi
    apply mk_mem_periodicPts (n := j-i) (by omega)
    change g^[j-i] (g^[i] x) = _
    rw [← iterate_add_apply, Nat.sub_add_cancel lt.le, eq]
  have bound : (range (K+1)).card ≤ B.card := by
    apply card_le_card_of_injOn (fun i ↦ g^[i] x)
    · intro i hi
      by_contra out
      exact no i (Nat.le_of_lt_succ (mem_range.mp hi)) (cover _ out)
    · intro i hi j hj eq
      rcases lt_trichotomy i j with h | h | h
      · exact (diff i j (Nat.le_of_lt_succ (mem_range.mp hi)) h eq).elim
      · exact h
      exact (diff j i (Nat.le_of_lt_succ (mem_range.mp hj)) h eq.symm).elim
  rw [card_range] at bound
  omega

/-- The actual action used for the comparison is a block of K equal letters. -/
def clock (g : Q → Q) (K : ℕ) := (g^[K])^[(Fintype.card Q).factorial]

theorem clock_fixes (K : ℕ) (hx : x ∈ periodicPts g) : clock g K x = x := by
  obtain ⟨d,hd,h⟩ := hx
  exact isPeriodicPt_factorial_card_of_mem_periodicPts (mk_mem_periodicPts hd (h.iterate K))

theorem clock_agrees (cover : ∀ x ∉ B, x ∈ periodicPts g) (small : B.card ≤ K)
    (x : Q) : g^[K] (clock g K x) = g^[K] x := by
  unfold clock
  rw [← iterate_succ_apply' (g^[K]), iterate_succ_apply (g^[K])]
  exact clock_fixes K (reaches_periodic cover small x)

theorem clock_in_range (g : Q → Q) (K : ℕ) (x : Q) :
    ∃ z, clock g K x = g^[K] z := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.factorial_pos (Fintype.card Q)).ne'
  unfold clock
  rw [hj, iterate_succ_apply']
  exact ⟨_,rfl⟩

theorem clock_periodic (cover : ∀ x ∉ B, x ∈ periodicPts g) (small : B.card ≤ K)
    (x : Q) : clock g K x ∈ periodicPts g := by
  obtain ⟨z,h⟩ := clock_in_range g K x
  rw [h]
  exact reaches_periodic cover small z

#print axioms periods_sum
#print axioms clock_agrees

end Cerny177.Waves
