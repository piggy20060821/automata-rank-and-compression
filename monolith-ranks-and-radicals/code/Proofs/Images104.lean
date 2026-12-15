/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Probe104

/-!
# The family of all least nonconstant word images
-/

@[expose] public section

noncomputable section

namespace Cerny104

open Finset Augmentation

namespace Design

variable {Q A K : Type*} [DecidableEq Q] [Fintype Q] [Field K]
  {δ : A → Q → Q} {r k : ℕ} {E F : Finset Q} {w : List A}

/-- Genuine minimum over all words, strictly between one and the state count. -/
structure Former (δ : A → Q → Q) (r : ℕ) : Prop where
  large : 3 ≤ r
  singular : r < Fintype.card Q
  occurs : ∃ w, rk δ w = r
  minimal : ∀ w, 1 < rk δ w → r ≤ rk δ w

open scoped Classical in
def images (δ : A → Q → Q) (r : ℕ) : Finset (Finset Q) :=
  univ.filter (fun E ↦ ∃ w : List A, rk δ w = r ∧ colours (run δ w) = E)

theorem mem_images :
    E ∈ images δ r ↔ ∃ w : List A, rk δ w = r ∧ colours (run δ w) = E := by
  classical
  simp [images]

theorem image_mem (h : rk δ w = r) : colours (run δ w) ∈ images δ r :=
  mem_images.mpr ⟨w,h,rfl⟩

theorem Former.nonempty (m : Former δ r) : (images δ r).Nonempty := by
  obtain ⟨w,h⟩ := m.occurs
  exact ⟨_,image_mem h⟩

theorem uniform (he : E ∈ images δ r) : E.card = r := by
  obtain ⟨v,h,rfl⟩ := mem_images.mp he
  exact h

theorem colours_cat (δ : A → Q → Q) (v w : List A) :
    colours (run δ (v ++ w)) = (colours (run δ v)).image (run δ w) := by
  rw [colours,colours,image_image,run_cat]

theorem colours_sub (f g : Q → Q) : colours (g ∘ f) ⊆ colours g := by
  intro x hx
  obtain ⟨y,rfl⟩ := mem_colours.mp hx
  exact mem_colours.mpr ⟨_,rfl⟩

theorem Former.follow (m : Former δ r) (he : E ∈ images δ r) (v : List A)
    (nt : 1 < (E.image (run δ v)).card) : E.image (run δ v) ∈ images δ r := by
  obtain ⟨w,h,rfl⟩ := mem_images.mp he
  rw [← colours_cat] at nt ⊢
  apply image_mem
  apply le_antisymm _ (m.minimal _ nt)
  change (colours (run δ (w ++ v))).card ≤ r
  rw [colours_cat]
  exact card_image_le.trans h.le

theorem Former.test (m : Former δ r) (h : rk δ w = r) :
    Colour (images δ r) r (run δ w) where
  hr := m.large
  rank := h
  test := by
    intro E he b
    have s := uniform (m.follow he w b)
    apply eq_of_subset_of_card_le _ (show (colours (run δ w)).card ≤ _ from h.le.trans s.ge)
    obtain ⟨v,_,rfl⟩ := mem_images.mp he
    rw [← colours_cat,run_cat]
    exact colours_sub _ _

theorem Former.detect (m : Former δ r) (irr : Irred K δ)
    {v : V Q K} (nv : v ≠ 0) : ∃ w, rk δ w = r ∧ action K (run δ w) v ≠ 0 := by
  obtain ⟨w,h⟩ := m.occurs
  have b : 1 < (colours (run δ w)).card := (by have a := m.large; omega : 1 < r).trans_eq h.symm
  obtain ⟨u,x⟩ := irr.probe b nv
  rw [← run_cat] at x
  refine ⟨u ++ w, ?_, x⟩
  apply le_antisymm
  · change (colours (run δ (u ++ w))).card ≤ r
    rw [run_cat]
    exact (card_le_card (colours_sub _ _)).trans h.le
  apply m.minimal
  exact lt_of_not_ge (fun no ↦ x (action_low no v))

theorem Former.hasLive (m : Former δ r) (irr : Irred K δ) (h : rk δ w = r) :
    (live (images δ r) (run δ w)).Nonempty := by
  obtain ⟨E,he⟩ := m.nonempty
  have hr := m.large
  have s := uniform he
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (by omega : 1 < E.card)
  have b : 1 < (colours (run δ w)).card := (by omega : 1 < r).trans_eq h.symm
  obtain ⟨u,a⟩ := irr.probe b (diff_nonzero K ne)
  rw [action_diff,Function.comp_apply,Function.comp_apply] at a
  have e : run δ w (run δ u x) ≠ run δ w (run δ u y) := by
    intro eq
    exact a (by rw [eq,diff_self])
  have eu : 1 < (E.image (run δ u)).card := one_lt_card.mpr
    ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,fun j ↦ e (congrArg _ j)⟩
  exact ⟨_,mem_live.mpr ⟨m.follow he u eu,one_lt_card.mpr
    ⟨_,mem_image_of_mem _ (mem_image_of_mem _ hx),_,
      mem_image_of_mem _ (mem_image_of_mem _ hy),e⟩⟩⟩

theorem Former.overlap (m : Former δ r) (simple : Simple δ) :
    ∃ E ∈ images δ r, ∃ F ∈ images δ r, E ≠ F ∧ (E ∩ F).Nonempty := by
  by_contra! b
  let s := fun x y ↦ x=y ∨ ∃ E ∈ images δ r, x ∈ E ∧ y ∈ E
  have ident {X Y} (a : X ∈ images δ r) (c : Y ∈ images δ r) {z : Q} (x : z ∈ X) (y : z ∈ Y) :
      X = Y := by
    by_contra e
    exact (show (X ∩ Y).Nonempty from ⟨z,mem_inter.mpr ⟨x,y⟩⟩).ne_empty (b X a Y c e)
  have eq : Equivalence s := by
    refine ⟨fun x ↦ Or.inl rfl,?_,?_⟩
    · rintro x y (e|⟨E,h,u,v⟩)
      · exact Or.inl e.symm
      exact Or.inr ⟨E,h,v,u⟩
    rintro x y z (rfl|⟨E,h,u,v⟩) t
    · exact t
    rcases t with rfl|⟨F,j,p,q⟩
    · exact Or.inr ⟨E,h,u,v⟩
    have e := ident h j v p
    subst F
    exact Or.inr ⟨E,h,u,q⟩
  have cl : ∀ a x y, s x y → s (δ a x) (δ a y) := by
    rintro a x y (rfl|⟨E,h,u,v⟩)
    · exact Or.inl rfl
    by_cases e : δ a x = δ a y
    · exact Or.inl e
    have j : 1 < (E.image (δ a)).card :=
      one_lt_card.mpr ⟨_,mem_image_of_mem _ u,_,mem_image_of_mem _ v,e⟩
    exact Or.inr ⟨_,m.follow h [a] j,mem_image_of_mem _ u,mem_image_of_mem _ v⟩
  obtain ⟨E,he⟩ := m.nonempty
  have hr := m.large
  have h := uniform he
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (by omega : 1 < E.card)
  have all := simple s eq cl ⟨x,y,ne,Or.inr ⟨E,he,hx,hy⟩⟩
  have full : univ ⊆ E := by
    intro z _
    rcases all x z with rfl|⟨F,hf,p,q⟩
    · exact hx
    exact ident he hf hx p ▸ q
  have z := card_le_card full
  rw [card_univ,h] at z
  exact m.singular.not_ge z

theorem Former.multiple (m : Former δ r) (simple : Simple δ) :
    1 < (images δ r).card := by
  obtain ⟨E,a,F,b,e,_⟩ := m.overlap simple
  exact one_lt_card.mpr ⟨E,a,F,b,e⟩

theorem Former.two (m : Former δ r) (simple : Simple δ) (g : Regular (images δ r) k) :
    2 ≤ k := by
  obtain ⟨E,a,F,b,e,x,hx⟩ := m.overlap simple
  rw [← g x]
  exact one_lt_card.mpr ⟨E,mem_star.mpr ⟨a,(mem_inter.mp hx).1⟩,
    F,mem_star.mpr ⟨b,(mem_inter.mp hx).2⟩,e⟩

end Design

end Cerny104
