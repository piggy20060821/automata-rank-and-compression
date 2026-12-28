/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Extend189
public import Escape132

/-!
# A closed set of unique predecessors forces the minimum
-/

@[expose] public section

noncomputable section

namespace Cerny189.Loops

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny174 Cerny174.Events
open scoped Classical
open Module

variable {Q A : Type*} [Fintype Q] [DecidableEq Q]
    {δ : A → Q → Q} {R : Finset Q} {t u v w z : List A}
    {L U : Finset (List A)} {n B e h k K : ℕ} {θ : ℝ} {σ : Q → Fin K → Bool}
    {G S P E X : Finset Q} {x y b : Q} {m s j : ℕ} {p : List A}
    {d r H l : ℕ} {F : Finset Q}



def crop (R : Finset Q) : (Q → ℝ) →ₗ[ℝ] (R → ℝ) where
  toFun f x := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq Q] in
theorem crop_cost (R : Finset Q) :
    finrank ℝ (LinearMap.ker (crop R)) ≤ Fintype.card Q - R.card := by
  have all : Function.Surjective (crop R) := by
    intro f
    let g : R → Q := Subtype.val
    have inj : Function.Injective g := Subtype.val_injective
    exact ⟨Function.extend g f 0, funext (inj.extend_apply f 0)⟩
  have h := (crop R).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr all] at h
  simp only [finrank_top,finrank_pi,Fintype.card_coe] at h
  omega

def readAt (δ : A → Q → Q) (a : A) : (Q → ℝ) →ₗ[ℝ] (Q → ℝ) where
  toFun f i := f (δ a i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem closed_full (sc : TransitiveAction δ) (frame : R = out δ p)
    (sub : X ⊆ R) (ne : X.Nonempty)
    (stay : ∀ u : List A, u.length ≤ Fintype.card Q - R.card + 1 →
      ∀ z ∈ R, run δ (u++p) z ∈ X ↔ z ∈ X) : X = R := by
  let f (w : List A) (i : Q) : ℝ := if run δ (w++p) i ∈ X then 1 else 0
  have ok (a u) : f (a::u) = readAt δ a (f u) := rfl
  have hold (u : List A) (t : u.length ≤ Fintype.card Q - R.card + 1) :
      crop R (f u) = crop R (f []) := by
    funext z
    change f u z = f [] z
    unfold f
    simp only [stay u t z z.property,stay [] (Nat.zero_le _) z z.property]
  obtain ⟨i,hi⟩ := ne
  refine Subset.antisymm sub ?_
  intro y hy
  rw [frame] at hy
  obtain ⟨b,_,rfl⟩ := mem_go.mp hy
  obtain ⟨w,e⟩ := sc i b
  have h : f w i = f [] i :=
    congrFun (extend f (readAt δ) ok _ (crop_cost R) hold w) ⟨i,sub hi⟩
  unfold f at h
  rw [ite_eq_left ((stay [] (Nat.zero_le _) i (sub hi)).mpr hi),run_cat,Function.comp_apply,e] at h
  by_contra no
  simp [no] at h

theorem onto
    (all : ∀ u : List A, u.length ≤ Fintype.card Q - R.card + 1 →
      go δ R (u++p) = R) (w : List A) : R.card ≤ (out δ w).card := by
  have s : go δ R p = R := all [] (Nat.zero_le _)
  have h := Cerny132.escape_kernel s all w
  rw [go_append] at h
  exact (card_le_card h).trans ((go_le ..).trans (card_le_card (go_sub ..)))

theorem closed_min (sc : TransitiveAction δ) (frame : R = out δ p)
    (sub : X ⊆ R) (ne : X.Nonempty)
    (back : ∀ u : List A, u.length ≤ Fintype.card Q - R.card + 1 →
      ∀ y ∈ X, ∃ z ∈ X, ∀ i ∈ R, run δ (u++p) i = y ↔ i = z)
    (w : List A) : R.card ≤ (out δ w).card := by
  have hit (u : List A) (t : u.length ≤ Fintype.card Q - R.card + 1) :
      go δ X (u++p) = X := by
    symm
    apply eq_of_subset_of_card_le _ (go_le ..)
    intro y hy
    obtain ⟨q,hq,h⟩ := back u t y hy
    exact mem_go.mpr ⟨q,hq,(h q (sub hq)).mpr rfl⟩
  have all : X = R := by
    refine closed_full sc frame sub ne ?_
    intro u hu i hi
    refine ⟨fun hx ↦ ?_,fun hx ↦ (hit u hu).subset (run_mem hx ..)⟩
    obtain ⟨z,hz,b⟩ := back u hu _ hx
    exact (b i hi).mp rfl ▸ hz
  apply onto (δ:=δ) (p:=p) _ w
  intro u hu
  simpa only [all] using hit u hu

end Cerny189.Loops
