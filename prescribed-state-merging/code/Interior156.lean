/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RedirectPure156

/-!
# Prepending a route to a protected interior
-/

@[expose] public section

noncomputable section

namespace Cerny156

namespace Redirect

open Finset Cerny104 Cerny155.Redirect
open scoped Classical

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {S V W X Y Z : Finset Q} {L h t l j i c : ℕ} {u v : List A} {x : Q}

omit [Fintype Q] in
theorem stay_mono (sub : X ⊆ Y) (δ : A → Q → Q) (W : Finset Q) (v : List A) :
    stay δ W X v ⊆ stay δ W Y v := by
  induction v generalizing X Y with
  | nil => exact sub
  | cons a v ih =>
    exact ih (X:=restrictStep δ W X a) (Y:=restrictStep δ W Y a)
      (inter_subset_inter (image_mono (δ a) sub) (Subset.refl _))

omit [Fintype Q] in
theorem stay_sub (sub : X ⊆ W) (δ : A → Q → Q) (v : List A) :
    stay δ W X v ⊆ W := by
  induction v generalizing X with
  | nil => exact sub
  | cons a v ih => exact ih (X:=restrictStep δ W X a) inter_subset_right

omit [Fintype Q] in
theorem interior_sub (δ : A → Q → Q) (S V : Finset Q) (u v : List A) :
    interior δ S V (u++v) ⊆ interior δ S V v := by
  rw [interior,stay_cat]
  exact stay_mono (stay_sub (Subset.refl _) δ u) δ _ _

omit [Fintype Q] in
theorem route (p : Paid δ S V x i c) :
    ∃ u : List A, u.length = i ∧ x ∈ carry δ S V S u := by
  induction p with
  | start m => exact ⟨[],rfl,m⟩
  | step _ a m ih =>
    obtain ⟨u,rfl,e⟩ := ih
    refine ⟨u++[a],by simp,?_⟩
    rw [carry_cat]
    exact mem_union_right _ (mem_inter.mpr ⟨mem_image.mpr ⟨_,e,rfl⟩,m⟩)

omit [Fintype Q] in
theorem track (δ : A → Q → Q) (S V X : Finset Q) (v : List A) :
    stay δ (V \ S) X v ⊆ carry δ S V X v := by
  induction v generalizing X with
  | nil => exact Subset.rfl
  | cons a v ih =>
    have step : restrictStep δ (V \ S) X a ⊆ advance δ S V X a :=
      (inter_subset_inter (Subset.refl _) sdiff_subset).trans subset_union_right
    exact (ih _).trans (carry_mono step δ S V v)

theorem target (r : Remnant δ S V L) (p : Spans δ S V j)
    (m : x ∈ interior δ S V v) :
    ∃ u : List A, u.length ≤ Fintype.card Q ∧ x ∈ carry δ S V S (u++v) := by
  obtain ⟨f,d,_⟩ := p.routes r.sub
  have a : interior δ S V v ⊆ (V \ S).biUnion (fun y ↦ stay δ (V \ S) {y} v) := by
    clear m
    generalize e : V \ S = W
    unfold interior
    rw [e]
    suffices ∀ X : Finset Q, stay δ W X v ⊆ X.biUnion (fun y ↦ stay δ W {y} v)
      from this W
    intro X
    induction v generalizing X with
    | nil => simp [stay]
    | cons a v ih =>
      intro z hz
      obtain ⟨y,m,s⟩ := mem_biUnion.mp (ih (restrictStep δ W X a) hz)
      obtain ⟨u,t⟩ := mem_inter.mp m
      obtain ⟨b,g,rfl⟩ := mem_image.mp u
      apply mem_biUnion.mpr
      refine ⟨b,g,?_⟩
      have h : {δ a b} ⊆ restrictStep δ W {b} a := singleton_subset_iff.mpr
        (mem_inter.mpr ⟨mem_image.mpr ⟨b,mem_singleton_self _,rfl⟩,t⟩)
      exact stay_mono h δ W v s
  obtain ⟨y,b,z⟩ := mem_biUnion.mp (a m)
  obtain ⟨i,l,c,_,t⟩ := d _ (mem_sdiff.mp b).1
  obtain ⟨u,rfl,s⟩ := route t
  refine ⟨u,l.trans ((Nat.sub_le _ _).trans (card_le_univ V)),?_⟩
  rw [carry_cat]
  exact carry_mono (singleton_subset_iff.mpr s) δ S V v (track δ S V {y} v z)

#print axioms target

end Redirect

end Cerny156
