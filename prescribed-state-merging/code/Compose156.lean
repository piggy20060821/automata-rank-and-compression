/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Transport156

/-!
# Composition with exact input length
-/

@[expose] public section

noncomputable section

namespace Cerny156

namespace Growth

open Finset Cerny104 Cerny155.Redirect Cerny156.Redirect
open scoped Classical

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {S V C R P D E X Y Z : Finset Q} {L T h t l j i k b : ℕ} {u v w : List A} {x y : Q}

def domain (δ : A → Q → Q) (u : List A) (P E : Finset Q) :=
  P.filter fun x ↦ run δ u x ∈ E

omit [Fintype Q] in
theorem repr (δ : A → Q → Q) (u v : List A) (R P D E X : Finset Q) :
    liftSet δ (u++v) (liftSet δ v D E R) (domain δ u P E) X =
      liftSet δ v D E (liftSet δ u R P X) := by
  have a : ((X ∩ domain δ u P E).image (run δ (u++v))) =
      (((X ∩ P).image (run δ u) ∩ E).image (run δ v)) := by
    ext y
    constructor
    · intro m
      obtain ⟨x,h,rfl⟩ := mem_image.mp m
      obtain ⟨e,d⟩ := mem_inter.mp h
      obtain ⟨j,k⟩ := mem_filter.mp d
      exact mem_image.mpr ⟨_,mem_inter.mpr ⟨mem_image.mpr ⟨_,mem_inter.mpr ⟨e,j⟩,rfl⟩,k⟩,
        by rw [run_cat];rfl⟩
    intro m
    obtain ⟨z,t,rfl⟩ := mem_image.mp m
    obtain ⟨y,i⟩ := mem_inter.mp t
    obtain ⟨x,h,rfl⟩ := mem_image.mp y
    obtain ⟨e,d⟩ := mem_inter.mp h
    exact mem_image.mpr ⟨_,mem_inter.mpr ⟨e,mem_filter.mpr ⟨d,i⟩⟩,by rw [run_cat];rfl⟩
  simp only [liftSet,union_inter_distrib_right,image_union,union_assoc,a]

omit [Fintype Q] in
theorem Transfer.chain (p : Transfer δ L T u R P) (q : Transfer δ L T v D E)
    (cost : L+(u++v).length ≤ T) :
    Transfer δ L T (u++v) (liftSet δ v D E R) (domain δ u P E) := by
  rw [List.length_append] at cost
  refine ⟨q.move p.free (by rw [List.length_append];omega)
    (by rw [List.length_append];omega),?_,?_⟩
  · intro x m y z
    obtain ⟨a,b⟩ := mem_filter.mp z
    rw [run_cat,Function.comp_apply,List.length_append]
    rcases mem_union.mp m with i|g
    · exact (q.apart _ i _ b).down (by omega)
    obtain ⟨l,f,rfl⟩ := mem_image.mp g
    exact shifted (p.apart _ (mem_inter.mp f).1 _ a) (by omega)
  intro X a
  rw [repr]
  rw [List.length_append] at a
  exact (p.grow X (a.down (by omega))).trans (q.grow _
    (p.move a (by omega) (by omega)))

omit [Fintype Q] in
theorem narrower (δ : A → Q → Q) (u v : List A) (P E : Finset Q) :
    (domain δ u P E).image (run δ (u++v)) ⊆ E.image (run δ v) := by
  intro y t
  obtain ⟨x,h,rfl⟩ := mem_image.mp t
  exact mem_image.mpr ⟨_,(mem_filter.mp h).2,by rw [run_cat];rfl⟩

/-- Actual motion alone supplies a transfer at zero overhead. -/
theorem plain (δ : A → Q → Q) (v : List A) (L T : ℕ) :
    Transfer δ L T v ∅ univ := by
  refine ⟨by simp [Free],by simp,?_⟩
  intro X p
  simpa only [liftSet,inter_univ,empty_union] using
    (card_image_of_injOn (p.injects (v:=v) (by omega))).ge

#print axioms Transfer.chain

end Growth

end Cerny156
