/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import ColumnPull179

/-!
# The two disjoint endpoint sets at the last visible discrepancy
-/

@[expose] public section

noncomputable section

namespace Cerny179.Priced

open Finset
open scoped Classical

open Cerny104 Cerny105 Cerny110 Cerny123 Cerny124

open Cerny177 Cerny177.Waves
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y z i j : Q} {b : A} {u v w t p : List A} {B : Finset Q}
    {x β r e : ℝ} {f g : Q → ℝ} {K L H M n h : ℕ} {T ε : ℝ} {P : Finset ℕ}

open Function

variable {D : Q → ℝ} {S U V : Finset Q} {m d : ℕ} {F : (Q → ℝ) → Prop}

def cuts (a : Q → Q) (S : Finset Q) (m : ℕ) :=
  univ.filter fun z ↦ ret a (a^[m] z) ≠ a^[m] z ∧
    (ret a (a^[m] z) ∈ S ∨ a^[m] z ∈ S)

def front (a : Q → Q) (S : Finset Q) (m : ℕ) :=
  ((cuts a S m).image (fun i ↦ ret a (a^[m] i))) ∩ S

def back (a : Q → Q) (S : Finset Q) (m : ℕ) :=
  ((cuts a S m).image (a^[m])) ∩ S

theorem cuts_zero {a : Q → Q} (clean : ¬ (cuts a S 0).Nonempty) :
    ∀ z ∈ S, z ∈ periodicPts a ∧ ∀ i, ret a i = z → i = z := by
  intro z hz
  have fixed : ret a z = z := by
    by_contra ne
    exact clean ⟨z,mem_filter.mpr ⟨mem_univ _,ne,Or.inr hz⟩⟩
  refine ⟨fixed ▸ ret_periodic a z,fun i hi ↦ ?_⟩
  by_contra ne
  have diff : ret a i ≠ i := by rw [hi]; exact Ne.symm ne
  exact clean ⟨i,mem_filter.mpr ⟨mem_univ _,diff,Or.inl (hi.symm ▸ hz)⟩⟩

theorem last_cut (δ : A → Q → Q) (b : A) (S : Finset Q)
    (live : (cuts (δ b) S 0).Nonempty) :
    ∃ m ≤ Fintype.card Q, (cuts (δ b) S m).Nonempty ∧
      cuts (δ b) S m ⊆ univ \ out δ [b] := by
  let I := (range (Fintype.card Q+1)).filter fun m ↦ (cuts (δ b) S m).Nonempty
  have m0 : 0 ∈ I := mem_filter.mpr ⟨mem_range.mpr (by omega),live⟩
  let m := I.max' ⟨0,m0⟩
  have hm := mem_filter.mp (I.max'_mem ⟨0,m0⟩)
  have small : m < Fintype.card Q+1 := mem_range.mp hm.1
  have yes : (cuts (δ b) S m).Nonempty := hm.2
  have lt : m < Fintype.card Q := by
    by_contra! h
    obtain ⟨i,hi⟩ := yes
    apply (mem_filter.mp hi).2.1
    rw [show m = Fintype.card Q by omega, ← ret_comm, ret_early]
  refine ⟨m,lt.le,yes,fun z mz ↦ mem_sdiff.mpr ⟨mem_univ _,?_⟩⟩
  intro present
  obtain ⟨i,_,rfl⟩ := mem_go.mp present
  have step : m+1 ∈ I := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),i,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rw [iterate_succ_apply]
    exact (mem_filter.mp mz).2
  have impossible : m+1 ≤ m := I.le_max' _ step
  omega

theorem cut_ends {a : Q → Q} (ne : (cuts a S m).Nonempty)
    (few : (cuts a S m).card ≤ d) :
    Disjoint (front a S m) (back a S m) ∧ (front a S m ∪ back a S m).Nonempty ∧
    (front a S m).card ≤ d ∧ (back a S m).card ≤ d := by
  refine ⟨?_,?_,(card_le_card inter_subset_left).trans (card_image_le.trans few),
    (card_le_card inter_subset_left).trans (card_image_le.trans few)⟩
  · apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨i,_,e⟩ := mem_image.mp (mem_inter.mp hz).1
    obtain ⟨j,mj,rfl⟩ := mem_image.mp (mem_inter.mp hz').1
    have cyc : a^[m] j ∈ periodicPts a := e ▸ ret_periodic a _
    exact (mem_filter.mp mj).2.1 (clock_fixes _ cyc)
  obtain ⟨i,hi⟩ := ne
  rcases (mem_filter.mp hi).2.2 with yes|yes
  · exact ⟨_,mem_union_left _ (mem_inter.mpr ⟨mem_image_of_mem _ hi,yes⟩)⟩
  exact ⟨_,mem_union_right _ (mem_inter.mpr ⟨mem_image_of_mem _ hi,yes⟩)⟩

#print axioms last_cut
#print axioms cut_ends

end Cerny179.Priced
