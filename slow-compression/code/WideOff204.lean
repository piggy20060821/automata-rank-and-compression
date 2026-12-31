/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import WideLoss204

/-!
# Count only the pairs outside a set of m-2 helpers

A pair that occurs in no eligible support can be appended as a new
mark by adjoining the same helpers. The argument uses actual pairs and
has no assumption that eligible supports themselves contain the helpers.
-/

@[expose] public section

namespace Cerny204.Wide

open Finset Cerny203.Wide
open scoped Classical

variable {Q L : Type*} [DecidableEq Q] {H I : Finset Q} {Z A : Finset (Finset Q)}
  {m T a b : ℕ} {F : L → Q → Q}

/-- Eligible pairs disjoint from the helpers. -/
def Off (H e : Finset Q) : Prop := e.card = 2 ∧ Disjoint H e

/-- Add the helper set to each marked pair. -/
def padded (H : Finset Q) (Z : Finset (Finset Q)) := Z.image fun e ↦ H ∪ e

theorem helper_marks (away : ∀ e ∈ Z, Off H e) (rows : ∀ e ∈ Z, H ∪ e ∈ A) :
    PairMarks A Z := by
  refine ⟨fun e he ↦ (away e he).1, ?_⟩
  intro D sub nz
  obtain ⟨e, he⟩ := nz
  have inZ := sub he
  refine ⟨e, he, H ∪ e, rows _ inZ, subset_union_right, ?_⟩
  intro f hf incl
  obtain ⟨two, dis⟩ := away _ (sub hf)
  apply eq_of_subset_of_card_le _ (by rw [two, (away _ inZ).1])
  intro x hx
  exact (mem_union.mp (incl hx)).resolve_left fun hi ↦ disjoint_left.mp dis hi hx

theorem helper_rows (away : ∀ e ∈ Z, Off H e) (size : H.card + 2 = m) :
    Uniform (padded H Z) m ∧ PairMarks (padded H Z) Z := by
  refine ⟨?_, helper_marks away (fun _ h ↦ mem_image_of_mem _ h)⟩
  intro S hs
  obtain ⟨e, he, rfl⟩ := mem_image.mp hs
  obtain ⟨two, dis⟩ := away _ he
  rw [card_union_of_disjoint dis, two, size]

variable [Fintype Q]

/-- A list of pairs which covers all occurrences outside H on eligible rows
bounds their Frankl capacity. -/
theorem off_capacity {eligible : Finset Q → Prop} (size : H.card + 2 = m)
    (safe : ∀ S, eligible S → S.card = m → ∀ e, Off H e → e ⊆ S → e ∈ Z) :
    Capacity eligible m Z.card := by
  intro Y shape used P marks
  by_cases fits : m ≤ Fintype.card Q
  · let K := Hᶜ.powersetCard 2
    let D := K \ Z
    have away (e : Finset Q) (he : e ∈ D) : Off H e := by
      obtain ⟨sub, two⟩ := mem_powersetCard.mp (mem_sdiff.mp he).1
      exact ⟨two, disjoint_left.mpr fun _ hx hi ↦ (mem_compl.mp (sub hi)) hx⟩
    obtain ⟨uniform, added⟩ := helper_rows away size
    have fresh : ∀ e ∈ D, ∀ S ∈ Y, ¬e ⊆ S := by
      intro e he S hs incl
      exact (mem_sdiff.mp he).2 (safe _ (used _ hs) (shape _ hs) _ (away _ he) incl)
    obtain ⟨joined, total⟩ := marks.append added fresh
    have both : Uniform (Y ∪ padded H D) m := by
      intro S hs
      exact (mem_union.mp hs).elim (shape _) (uniform _)
    have bill := joined.frankl both
    have full : K.card = room Q m := by
      unfold K room
      rw [card_powersetCard, card_compl, show Fintype.card Q - H.card =
        Fintype.card Q - m + 2 by omega]
    have cut : D.card + (K ∩ Z).card = K.card := card_sdiff_add_card_inter K Z
    have upper : (K ∩ Z).card ≤ Z.card := card_le_card inter_subset_right
    rw [total, ← show K.card = (Fintype.card Q - m + 2).choose 2 from full] at bill
    omega
  · by_cases ne : P.Nonempty
    · obtain ⟨e, he⟩ := ne
      obtain ⟨S, hs, _⟩ := marks.vis.covers he
      exact (fits ((shape _ hs).symm.trans_le (card_le_univ S))).elim
    · rw [not_nonempty_iff_eq_empty.mp ne, card_empty]
      exact Nat.zero_le _

omit [Fintype Q] in
/-- A pair in a continued hypothetical clique belongs to an actual image
of size at most m. The actual prefix may be chosen after seeing that pair. -/
theorem Covered.follow (paid : Covered F I A m T) {S e : Finset Q} (hs : From F A S)
    (two : e.card = 2) (sub : e ⊆ S) :
    ∃ w : List L, (move F I w).card ≤ m ∧ e ⊆ move F I w := by
  obtain ⟨D, hd, v, rfl⟩ := hs
  obtain ⟨x, y, ne, rfl⟩ := card_eq_two.mp two
  obtain ⟨p, hp, eqp⟩ := mem_image.mp (sub (mem_insert_self x {y}))
  obtain ⟨q, hq, eqq⟩ := mem_image.mp (sub (by simp : y ∈ ({x, y} : Finset Q)))
  have diff : p ≠ q := fun eq ↦ ne (eqp.symm.trans ((congrArg _ eq).trans eqq))
  obtain ⟨u, _, small, inside⟩ := paid D hd _ (card_pair diff) (pair_inside hp hq)
  refine ⟨u ++ v, ?_, ?_⟩
  · rw [move_append]
    exact (size_le ..).trans small
  · rw [move_append, ← eqp, ← eqq]
    exact pair_inside (mem_image_of_mem _ (inside (mem_insert_self ..)))
      (mem_image_of_mem _ (inside (by simp)))

theorem Covered.capacity (paid : Covered F I A m T) (size : H.card + 2 = m)
    (safe : ∀ w : List L, (move F I w).card ≤ m →
      ∀ e, Off H e → e ⊆ move F I w → e ∈ Z) :
    Capacity (From F A) m Z.card := by
  apply off_capacity size
  intro S hs _ e off sub
  obtain ⟨w, small, inside⟩ := paid.follow hs off.1 sub
  exact safe w small e off inside

/-- Relative version of paid_word. The estimate uses only the possible
co-occurrences outside H after a genuine full image of size at most m. -/
theorem paid_off (shape : Uniform A m) (low : ∃ w : List L, (move F univ w).card < m)
    (paid : Covered F univ A m T) (size : H.card + 2 = m)
    (safe : ∀ w : List L, (move F univ w).card ≤ m →
      ∀ e, Off H e → e ⊆ move F univ w → e ∈ Z)
    (residue : b < a) (large : pairCap (m - 2) a b < A.card) :
    ∃ w : List L, w.length + (a.choose 2 + b) ≤ T + Z.card ∧
      (move F univ w).card < m := by
  have ne := card_pos.mp (show 0 < A.card by omega)
  have active := loss_from_word shape ne (fun _ _ ↦ subset_univ _) low
  exact covered_word (by omega) shape active (paid.capacity size safe) paid residue large

#print axioms off_capacity
#print axioms paid_off

end Cerny204.Wide
