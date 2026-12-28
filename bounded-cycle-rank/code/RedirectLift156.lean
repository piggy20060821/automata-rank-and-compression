/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RedirectMany156
public import RedirectStep156

/-!
# Moving frames whose affordable conflicts all lift to the starting image
-/

@[expose] public section

noncomputable section

namespace Cerny156.Variable

open Finset

open Cerny104 Cerny155.Redirect Cerny156.Redirect
open scoped Classical

variable {Q A : Type*} [DecidableEq Q] {δ : A → Q → Q}
    {S X Y Z : Finset Q} {T U l : ℕ} {u v : List A}

/-- A frame can add arbitrary vertices as long as all endpoints of
its affordable edges are actual images of earlier vertices. -/
def Lift (δ : A → Q → Q) (T : ℕ) (X : Finset Q) (u : List A) (Y : Finset Q) :=
  ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ¬ Apart δ T x y → x ∈ X.image (run δ u)

theorem Lift.start (δ : A → Q → Q) (X : Finset Q) (T : ℕ) :
    Lift δ T X [] X := by
  intro x m _ _ _ _
  exact mem_image.mpr ⟨x,m,rfl⟩

theorem Lift.cat (a : Lift δ T X u Y) (b : Lift δ U Y v Z)
    {h : ℕ} (lo : h ≤ U) (time : h+v.length ≤ T) : Lift δ h X (u++v) Z := by
  intro x m y n ne p
  have q : ¬ Apart δ U x y := fun r ↦ p (r.down lo)
  obtain ⟨s,i,rfl⟩ := mem_image.mp (b _ m _ n ne q)
  obtain ⟨t,j,rfl⟩ := mem_image.mp (b _ n _ m ne.symm (fun r ↦ q r.symm))
  have z := a _ i _ j (fun e ↦ ne (congrArg _ e)) (fun r ↦ p (Crossing.travel r time))
  obtain ⟨k,l,rfl⟩ := mem_image.mp z
  exact mem_image.mpr ⟨k,l,by rw [run_cat]; rfl⟩

theorem Lift.drop (a : Lift δ T X u Z) (b : Free δ l (Y.image (run δ u)))
    (lim : l ≤ T) : Free δ l (Z \ (X \ Y).image (run δ u)) := by
  have old : ∀ z ∈ Z \ (X \ Y).image (run δ u), ∀ y ∈ Z, z ≠ y →
      ¬ Apart δ l z y → z ∈ Y.image (run δ u) := by
    intro z hz y hy ne p
    obtain ⟨m,n⟩ := mem_sdiff.mp hz
    obtain ⟨s,i,rfl⟩ := mem_image.mp (a _ m _ hy ne (fun r ↦ p (r.down lim)))
    have d : s ∈ Y := by
      by_contra e
      exact n (mem_image.mpr ⟨s,mem_sdiff.mpr ⟨i,e⟩,rfl⟩)
    exact mem_image.mpr ⟨s,d,rfl⟩
  intro z m y n ne
  by_contra p
  exact p (b _ (old _ m _ (mem_sdiff.mp n).1 ne p) _
    (old _ n _ (mem_sdiff.mp m).1 ne.symm (fun r ↦ p r.symm)) ne)

theorem Lift.free (a : Lift δ T X u Y) (b : Free δ U X)
    (lim : l ≤ T) (time : l+u.length ≤ U) : Free δ l Y := by
  intro x m y n ne
  by_contra p
  have q : ¬ Apart δ T x y := fun r ↦ p (r.down lim)
  obtain ⟨s,i,rfl⟩ := mem_image.mp (a _ m _ n ne q)
  obtain ⟨t,j,rfl⟩ := mem_image.mp (a _ n _ m ne.symm (fun r ↦ q r.symm))
  exact p (Crossing.travel (b _ i _ j (fun e ↦ ne (congrArg _ e))) time)

/-- The closed neighbourhood of S intersected with the physical image Xu. -/
def occupied (δ : A → Q → Q) (T : ℕ) (X : Finset Q) (u : List A) (S : Finset Q) :=
  (X.image (run δ u)).filter fun x ↦ ∃ s ∈ S, ¬ Apart δ T s x

theorem insert_set (X : Finset Q) (u : List A) (a : Free δ T S) :
    Lift δ T X u (S ∪ (X.image (run δ u) \ occupied δ T X u S)) ∧
      (S ∪ (X.image (run δ u) \ occupied δ T X u S)).card + (occupied δ T X u S).card =
        S.card + (X.image (run δ u)).card := by
  let D := X.image (run δ u) \ occupied δ T X u S
  have away : ∀ s ∈ S, ∀ x ∈ D, Apart δ T s x := by
    intro s m x n
    obtain ⟨i,j⟩ := mem_sdiff.mp n
    by_contra z
    exact j (mem_filter.mpr ⟨i,s,m,z⟩)
  constructor
  · intro x m y n ne p
    rcases mem_union.mp m with r|r
    · rcases mem_union.mp n with k|k
      · exact (p (a _ r _ k ne)).elim
      · exact (p (away _ r _ k)).elim
    · exact (mem_sdiff.mp r).1
  · have dis : Disjoint S D := disjoint_left.mpr (fun _ m n ↦ (away _ m _ n).ne rfl)
    rw [card_union_of_disjoint dis,add_assoc,
      card_sdiff_add_card_eq_card (show occupied δ T X u S ⊆ X.image (run δ u)
        from filter_subset _ _)]

#print axioms Lift.cat
#print axioms Lift.drop
#print axioms insert_set

end Cerny156.Variable
