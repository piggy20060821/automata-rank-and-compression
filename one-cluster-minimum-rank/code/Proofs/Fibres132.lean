/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Returns132
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Counting the incidence of a fibre with all minimum images
-/

@[expose] public section

noncomputable section

namespace Cerny132

open Finset Cerny104 Cerny105 Cerny106

variable {Q A : Type*} [DecidableEq Q] {δ : A → Q → Q}
    {x y z : Q} {t u v w f : List A} {C I J R S T Y Z : Finset Q}
    {r i j k K q e B n : ℕ}

def cell (δ : A → Q → Q) (C : Finset Q) (w : List A) (y : Q) : Finset Q :=
  C.filter fun x ↦ run δ w x = y

def mass (δ : A → Q → Q) (C : Finset Q) (w : List A) (y : Q) : ℕ :=
  (cell δ C w y).card

def back (δ : A → Q → Q) (C : Finset Q) (w : List A) (Y : Finset Q) : Finset Q :=
  C.filter fun x ↦ run δ w x ∈ Y

def rest (δ : A → Q → Q) (C : Finset Q) (w : List A) (Y : Finset Q) : Finset Q :=
  C.filter fun x ↦ run δ w x ∉ Y

theorem in_cell : x ∈ cell δ C w y ↔ x ∈ C ∧ run δ w x = y := mem_filter

theorem in_back : x ∈ back δ C w Y ↔ x ∈ C ∧ run δ w x ∈ Y := mem_filter

theorem in_rest : x ∈ rest δ C w Y ↔ x ∈ C ∧ run δ w x ∉ Y := mem_filter

theorem cell_sub : cell δ C w y ⊆ C := filter_subset .. 

theorem rest_sub : rest δ C w Y ⊆ C := filter_subset ..

theorem mass_pos : 0 < mass δ C w y ↔ y ∈ go δ C w := by
  rw [mass,card_pos,cell,filter_nonempty_iff,mem_go]

theorem mass_cat (h : Fits δ C u) (w : List A) (y : Q) :
    mass δ C (u++w) y = (back δ C u (cell δ C w y)).card := by
  unfold mass
  congr 1
  ext x
  simp only [in_cell,in_back,run_cat,Function.comp_apply]
  exact ⟨fun ⟨a,b⟩ ↦ ⟨a,h.run a,b⟩,fun ⟨a,_,b⟩ ↦ ⟨a,b⟩⟩

theorem mass_sum (δ : A → Q → Q) (C : Finset Q) (w : List A) (Y : Finset Q) :
    ∑ y ∈ Y, mass δ C w y = (back δ C w Y).card :=
  sum_card_fiberwise_eq_card_filter _ _ _

theorem rest_count (h : ∀ y ∈ Y, mass δ C w y = K) :
    Y.card * K + (rest δ C w Y).card = C.card := by
  rw [← sum_const_nat h,mass_sum]
  exact card_filter_add_card_filter_not _

theorem mass_total (h : ∀ y ∈ go δ C w, mass δ C w y = K) :
    (go δ C w).card * K = C.card := by
  rw [← sum_const_nat h,mass_sum,back,filter_true_of_mem (fun _ a ↦ run_mem a δ w)]

theorem mass_single (hw : go δ C w = C) (hy : y ∈ C) :
    mass δ C w y = 1 := by
  have lo := mass_pos.mpr (hw.symm ▸ hy : y ∈ go δ C w)
  have inj := go_inj (le_of_eq (congrArg Finset.card hw.symm))
  apply le_antisymm _ lo
  apply card_le_one.mpr
  intro a ha b hb
  exact inj (cell_sub ha) (cell_sub hb) ((in_cell.mp ha).2.trans (in_cell.mp hb).2.symm)

variable [Fintype Q]

def arrivals (δ : A → Q → Q) (C : Finset Q) (r : ℕ) (w : List A) (y : Q) :=
  (fleet δ C r).filter fun I ↦ y ∈ go δ I w

theorem one_vote (M : Minimum δ r) (hi : I ∈ fleet δ C r) (w : List A) (y : Q) :
    ((cell δ C w y).filter (fun x ↦ x ∈ I)).card = if y ∈ go δ I w then 1 else 0 := by
  have a := (in_fleet.mp hi).1
  have b := M.inj (in_fleet.mp hi).2 w
  split
  next h =>
    obtain ⟨x,hx,rfl⟩ := mem_go.mp h
    apply card_eq_one.mpr
    refine ⟨x,?_⟩
    ext z
    simp only [mem_filter,in_cell,mem_singleton]
    exact ⟨fun ⟨⟨_,e⟩,hz⟩ ↦ b hz hx e,by rintro rfl; exact ⟨⟨a hx,rfl⟩,hx⟩⟩
  next h =>
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨e,j⟩ := mem_filter.mp hx
    exact h (mem_go.mpr ⟨x,j,(in_cell.mp e).2⟩)

theorem Hub.votes (H : Hub δ C r) (hx : x ∈ C) (w : List A) (y : Q) :
    mass δ C w y * (guests δ C r x).card = (arrivals δ C r w y).card := by
  calc
    _ = ∑ a ∈ cell δ C w y, (guests δ C r a).card :=
      (sum_const_nat (fun _ h ↦ H.equal_guests (cell_sub h) hx)).symm
    _ = ∑ I ∈ fleet δ C r, ((cell δ C w y).filter fun a ↦ a ∈ I).card := by
      simp only [guests,card_eq_sum_ones,sum_filter]
      exact sum_comm
    _ = _ := by
      rw [arrivals,card_eq_sum_ones,sum_filter]
      exact sum_congr rfl (fun _ h ↦ one_vote H.mn h w y)

end Cerny132
