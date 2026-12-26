/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Across156

/-!
# Local independent-set expansion inside every short genuine image
-/

@[expose] public section

noncomputable section

namespace Cerny156

namespace Growth

open Finset Cerny104 Cerny155.Redirect Cerny156.Redirect
open scoped Classical

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {S V C R P D E X Y Z : Finset Q} {L T h t l j i k b : ℕ} {u v w : List A} {x y : Q}

open Cerny105

/-- All points that can merge with a member of R through time H,
including those already in R. -/
def close (δ : A → Q → Q) (H : ℕ) (R : Finset Q) : Finset Q :=
  univ.filter fun y ↦ ∃ x ∈ R, ∃ w : List A, w.length ≤ H ∧ run δ w x = run δ w y

omit [DecidableEq Q] in
theorem mem_close : y ∈ close δ h R ↔
    ∃ x ∈ R, ∃ w : List A, w.length ≤ h ∧ run δ w x = run δ w y :=
  by simp [close]

omit [DecidableEq Q] in
theorem in_close (δ : A → Q → Q) (h : ℕ) (R : Finset Q) :
    R ⊆ close δ h R := fun _ m ↦ mem_close.mpr ⟨_,m,[],Nat.zero_le _,rfl⟩

def avoid (δ : A → Q → Q) (h : ℕ) (R : Finset Q) (v : List A) :=
  univ.filter fun x ↦ run δ v x ∉ close δ h R

theorem test (f : Free δ h R)
    (cap : ∀ X ⊆ out δ v ∩ close δ h R, Free δ L X → X.card ≤ R.card) :
    Transfer δ L (h+v.length) v R (avoid δ h R v) := by
  refine ⟨by simpa,?_,?_⟩
  · intro x m y d u b e
    exact (mem_filter.mp d).2 (mem_close.mpr ⟨x,m,u,by omega,e⟩)
  intro X d
  let P := avoid δ h R v
  have int : (X \ P).image (run δ v) ⊆ out δ v ∩ close δ h R := by
    intro y m
    obtain ⟨x,i,rfl⟩ := mem_image.mp m
    refine mem_inter.mpr ⟨mem_image.mpr ⟨x,mem_univ _,rfl⟩,?_⟩
    by_contra e
    exact (mem_sdiff.mp i).2 (mem_filter.mpr ⟨mem_univ _,e⟩)
  have spend := cap _ int (free_image (d.subset sdiff_subset) le_rfl)
  have inj := d.injects (v:=v) (by omega)
  have dis : Disjoint R ((X ∩ P).image (run δ v)) := by
    apply disjoint_left.mpr
    intro y a m
    obtain ⟨x,i,rfl⟩ := mem_image.mp m
    exact (mem_filter.mp (mem_inter.mp i).2).2 (in_close δ h R a)
  rw [card_image_of_injOn (inj.mono (show ↑(X \ P) ⊆ (X:Set Q) from
    fun _ m ↦ (mem_sdiff.mp m).1))] at spend
  have e := card_sdiff_add_card_inter X P
  change X.card ≤ (R ∪ ((X ∩ P).image (run δ v))).card
  rw [card_union_of_disjoint dis,card_image_of_injOn
    (inj.mono (show ↑(X ∩ P) ⊆ (X:Set Q) from fun _ m ↦ (mem_inter.mp m).1))]
  omega

/-- A local alternative on the true image. The initial set R need
not lie in that image. The same word v is paid for in every use. -/
theorem expand (sc : Cerny110.TransitiveAction δ)
    (reset : ∃ u : List A, ∀ x y, run δ u x = run δ u y)
    {a c : ℕ} (pos : 0 < a) (cp : 0 < c)
    (size : 2 ≤ Fintype.card Q) (big : bound a c ≤ Fintype.card Q)
    (cheap : v.length+Fintype.card Q ≤ c*Fintype.card Q)
    (time : L+Fintype.card Q^2/a ≤ h+v.length)
    (f : Free δ h R) (r : R.Nonempty)
    (outside : ¬out δ v ⊆ close δ h R) :
    ∃ X ⊆ out δ v ∩ close δ h R, Free δ L X ∧ R.card < X.card := by
  by_contra! cap
  obtain ⟨y,m,d⟩ := not_subset.mp outside
  obtain ⟨x,_,rfl⟩ := mem_image.mp m
  have a : (avoid δ h R v).Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,d⟩⟩
  exact (test f cap).excluded r a sc reset pos cp size big cheap time

#print axioms expand

end Growth

end Cerny156
