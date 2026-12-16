/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Capacity132

/-!
# Pulling mergeable partners back without forward invariance
-/

@[expose] public section

noncomputable section

namespace Cerny132

open Finset Cerny104 Cerny105 Cerny106

variable {Q A : Type*} {δ : A → Q → Q}
    {x y z : Q} {t u v w f : List A} {C I J R S T Y Z : Finset Q}
    {r i j k K q e B n : ℕ}

def Together (δ : A → Q → Q) (x y : Q) : Prop := ∃ w : List A, run δ w x = run δ w y

theorem Together.pre (w : List A) (h : Together δ (run δ w x) (run δ w y)) :
    Together δ x y := by
  obtain ⟨u,e⟩ := h
  exact ⟨w++u,by simpa only [run_cat,Function.comp_apply] using e⟩

theorem Together.symm (h : Together δ x y) : Together δ y x := by
  obtain ⟨w,e⟩ := h
  exact ⟨w,e.symm⟩

def partners (δ : A → Q → Q) (C : Finset Q) (x : Q) : Finset Q := by
  classical
  exact C.filter (Together δ x)

theorem in_partners : y ∈ partners δ C x ↔ y ∈ C ∧ Together δ x y := by
  classical
  exact mem_filter

def Solid (δ : A → Q → Q) (C R : Finset Q) := ∀ x ∈ R, partners δ C x ⊆ R

theorem Solid.apply (h : Solid δ C R) (hx : x ∈ R) (hy : y ∈ C) (m : Together δ x y) :
    y ∈ R := h x hx (in_partners.mpr ⟨hy,m⟩)

variable [DecidableEq Q]

theorem pull_partners (w : List A) (x : Q) (s : R ⊆ C)
    (p : partners δ C (run δ w x) ⊆ go δ R w) :
    partners δ C (run δ w x) ⊆ go δ (partners δ C x ∩ R) w := by
  intro z hz
  obtain ⟨y,hy,rfl⟩ := mem_go.mp (p hz)
  exact mem_go.mpr ⟨_,mem_inter.mpr ⟨in_partners.mpr
    ⟨s hy,Together.pre w (in_partners.mp hz).2⟩,hy⟩,rfl⟩

variable [Fintype Q]

theorem Together.least (h : Together δ x y) (M : Minimum δ r) :
    ∃ f, (out δ f).card = r ∧ run δ f x = run δ f y := by
  obtain ⟨w,e⟩ := h
  obtain ⟨u,q⟩ := M.hit
  exact ⟨w++u,M.all_hit q w,by rw [run_cat,Function.comp_apply,e]; rfl⟩

namespace Hub

variable (H : Hub δ C r)
include H

theorem count_le (hx : x ∈ C) (hy : y ∈ C) :
    (partners δ C y).card ≤ (partners δ C x).card := by
  obtain ⟨v,s,e⟩ := H.move x hx y hy
  rw [← e]
  have z : partners δ C (run δ v x) ⊆ go δ C v := by
    rw [s.onto]
    exact fun _ h ↦ (in_partners.mp h).1
  exact (card_le_card (pull_partners v x (Subset.refl C) z)).trans
    ((go_le ..).trans (card_le_card inter_subset_left))

theorem partners_in (hx : x ∈ C) (hw : Fits δ C w) (sub : R ⊆ C)
    (p : partners δ C (run δ w x) ⊆ go δ R w) :
    partners δ C x ⊆ R := by
  have k := H.count_le (hw.run hx) hx
  have e := eq_of_subset_of_card_le inter_subset_left
    (k.trans ((card_le_card (pull_partners w x sub p)).trans (go_le ..)))
  exact e ▸ inter_subset_right

theorem carry (s : Spin δ C w) (hx : x ∈ C) (hy : y ∈ C) (h : Together δ x y) :
    Together δ (run δ w x) (run δ w y) := by
  have a : partners δ C (run δ w x) ⊆ go δ (partners δ C x) w := by
    intro z hz
    have b := (in_partners.mp hz).1
    rw [← s.onto] at b
    obtain ⟨v,hv,rfl⟩ := mem_go.mp b
    exact mem_go.mpr ⟨v,in_partners.mpr ⟨hv,Together.pre w (in_partners.mp hz).2⟩,rfl⟩
  have e := eq_of_subset_of_card_le a
    ((go_le ..).trans (H.count_le (s.fits.run hx) hx))
  have k := run_mem (in_partners.mpr (show y ∈ C ∧ Together δ x y from ⟨hy,h⟩)) δ w
  rw [← e] at k
  exact (in_partners.mp k).2

end Hub

end Cerny132
