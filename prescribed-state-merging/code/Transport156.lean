/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import NoWindow156

/-!
# Transfers preserving independence and retaining original trajectories
-/

@[expose] public section

noncomputable section

namespace Cerny156

namespace Growth

open Finset Cerny104 Cerny155.Redirect Cerny156.Redirect
open scoped Classical

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {S V C R P D E X Y Z : Finset Q} {L T h t l j i k b : ℕ} {u v w : List A} {x y : Q}

/-- A stage reads v, retains the trajectories from the domain P and
adds R. It never includes a new move in the underlying automaton. -/
def liftSet (δ : A → Q → Q) (v : List A) (R P X : Finset Q) :=
  R ∪ ((X ∩ P).image (run δ v))

/-- A transfer has two budgets. The lower budget controls size, the
upper one separates every inserted label from every passing label. -/
structure Transfer (δ : A → Q → Q) (L T : ℕ) (v : List A)
    (R P : Finset Q) : Prop where
  free : Free δ (T-v.length) R
  apart : ∀ x ∈ R, ∀ y ∈ P, Apart δ (T-v.length) x (run δ v y)
  grow : ∀ X, Free δ (L+v.length) X → X.card ≤ (liftSet δ v R P X).card

omit [Fintype Q] [DecidableEq Q] in
theorem shifted (a : Apart δ h x y) (lim : t + v.length ≤ h) :
    Apart δ t (run δ v x) (run δ v y) := by
  intro u l c
  exact a (v++u) (by rw [List.length_append];omega)
    (by simpa only [run_cat,Function.comp_apply] using c)

omit [Fintype Q] in
theorem free_image (a : Free δ h X) (lim : t + v.length ≤ h) :
    Free δ t (X.image (run δ v)) := by
  intro x m y d n
  obtain ⟨z,g,rfl⟩ := mem_image.mp m
  obtain ⟨q,j,rfl⟩ := mem_image.mp d
  exact shifted (a z g q j (fun e ↦ n (congrArg (run δ v) e))) lim

omit [Fintype Q] in
theorem Transfer.residual (p : Transfer δ L T v R P)
    (a : Free δ h (X.image (run δ v))) (lim : h + v.length ≤ T) :
    Free δ h (liftSet δ v R P X) := by
  intro x m y e n
  rcases mem_union.mp m with u|d <;> rcases mem_union.mp e with f|g
  · exact (p.free _ u _ f n).down (by omega)
  · obtain ⟨z,t,rfl⟩ := mem_image.mp g
    exact (p.apart _ u _ (mem_inter.mp t).2).down (by omega)
  · obtain ⟨z,t,rfl⟩ := mem_image.mp d
    exact (p.apart _ f _ (mem_inter.mp t).2).symm.down (by omega)
  exact a.subset (image_mono (run δ v) (inter_subset_left (s₂:=P))) _ d _ g n

omit [Fintype Q] in
theorem Transfer.move (p : Transfer δ L T v R P)
    (a : Free δ h X) (price : t + v.length ≤ h)
    (lim : t + v.length ≤ T) : Free δ t (liftSet δ v R P X) :=
  p.residual (free_image a price) lim

omit [Fintype Q] in
theorem lift_mono (sub : X ⊆ Y) (δ : A → Q → Q) (v : List A) (R P : Finset Q) :
    liftSet δ v R P X ⊆ liftSet δ v R P Y :=
  union_subset_union (Subset.refl R) (image_mono _ (inter_subset_inter sub (Subset.refl P)))

omit [Fintype Q] in
theorem lift_bound (sub : Y ⊆ X) (δ : A → Q → Q) (v : List A) (R P : Finset Q) :
    (liftSet δ v R P X).card + Y.card ≤ (liftSet δ v R P Y).card + X.card := by
  have d : liftSet δ v R P X ⊆ liftSet δ v R P Y ∪ ((X \ Y).image (run δ v)) := by
    intro x m
    rcases mem_union.mp m with h|i
    · exact mem_union_left _ (mem_union_left _ h)
    obtain ⟨z,h,rfl⟩ := mem_image.mp i
    obtain ⟨a,b⟩ := mem_inter.mp h
    by_cases t : z ∈ Y
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_,mem_inter.mpr ⟨t,b⟩,rfl⟩))
    exact mem_union_right _ (mem_image.mpr ⟨_,mem_sdiff.mpr ⟨a,t⟩,rfl⟩)
  have v := (card_le_card d).trans ((card_union_le ..).trans
    (Nat.add_le_add_left card_image_le _))
  have e := card_sdiff_add_card_eq_card sub
  omega

#print axioms Transfer.move
#print axioms lift_bound

end Growth

end Cerny156
