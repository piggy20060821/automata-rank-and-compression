/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Images104

/-!
# Minimum tests and equality of kernels under every suffix
-/

@[expose] public section

noncomputable section

namespace Cerny104

namespace Layers
open Finset Design

variable {Q A : Type*} [DecidableEq Q] [Fintype Q] {δ : A → Q → Q}
  {r : ℕ} {a b v f : List A}

/-- This version includes rank two and the possibility that the minimum is full rank. -/
structure Minimum (δ : A → Q → Q) (r : ℕ) : Prop where
  lower : 1 < r
  occurs : ∃ w, rk δ w = r
  minimal : ∀ w, 1 < rk δ w → r ≤ rk δ w

def Same (p q : Q → Q) : Prop :=
  p = q ∨ ((∀ x y, p x = p y) ∧ ∀ x y, q x = q y)

def Parallel (δ : A → Q → Q) (r : ℕ) (a b : List A) : Prop :=
  ∀ f : List A, rk δ f = r → Same (run δ (a++f)) (run δ (b++f))

theorem two {p : Q → Q} : 1 < (colours p).card ↔ ∃ x y, p x ≠ p y := by
  rw [one_lt_card]
  constructor
  · rintro ⟨a,ha,b,hb,ne⟩
    obtain ⟨x,rfl⟩ := mem_colours.mp ha
    obtain ⟨y,rfl⟩ := mem_colours.mp hb
    exact ⟨x,y,ne⟩
  rintro ⟨x,y,ne⟩
  exact ⟨_,mem_colours.mpr ⟨x,rfl⟩,_,mem_colours.mpr ⟨y,rfl⟩,ne⟩

theorem suffix_le (v f : List A) (δ : A → Q → Q) : rk δ (v++f) ≤ rk δ f := by
  apply card_le_card
  rw [run_cat]
  exact colours_sub _ _

theorem Minimum.rank_suffix (m : Minimum δ r) (hf : rk δ f = r)
    (h : 1 < rk δ (v++f)) : rk δ (v++f) = r :=
  le_antisymm ((suffix_le v f δ).trans hf.le) (m.minimal _ h)

theorem Minimum.prop (m : Minimum δ r) (h : Parallel δ r a b) (v : List A) :
    Parallel δ r (a++v) (b++v) := by
  intro f hf
  rw [List.append_assoc,List.append_assoc]
  by_cases hi : 1 < rk δ (v++f)
  · exact h _ (m.rank_suffix hf hi)
  have l : ∀ x y, run δ (v++f) x = run δ (v++f) y := by
    intro x y
    exact by_contra fun ne ↦ hi (two.mpr ⟨x,y,ne⟩)
  rw [run_cat δ a,run_cat δ b]
  left
  exact funext fun _ ↦ l _ _

/-- Appending an arbitrary word followed by any fixed nonconstant word
    is enough to distinguish any prescribed pair of states. -/
theorem distinguish (s : Simple δ) (hf : 1 < rk δ f)
    {x y : Q} (ne : x ≠ y) :
    ∃ u, run δ (u++f) x ≠ run δ (u++f) y := by
  by_contra! h
  let E (i j : Q) := ∀ u : List A, run δ (u++f) i = run δ (u++f) j
  have he : Equivalence E :=
    ⟨fun _ _ ↦ rfl,fun eq u ↦ (eq u).symm,fun h k u ↦ (h u).trans (k u)⟩
  have stable : ∀ l i j, E i j → E (δ l i) (δ l j) :=
    fun l _ _ e u ↦ e (l::u)
  obtain ⟨p,q,g⟩ := two.mp hf
  exact g (s E he stable ⟨x,y,ne,h⟩ p q [])

theorem Minimum.separates (m : Minimum δ r) (s : Simple δ) {x y : Q} (ne : x ≠ y) :
    ∃ f, rk δ f = r ∧ run δ f x ≠ run δ f y := by
  obtain ⟨f,hf⟩ := m.occurs
  obtain ⟨v,hv⟩ := distinguish s (m.lower.trans_eq hf.symm) ne
  exact ⟨_,m.rank_suffix hf (two.mpr ⟨x,y,hv⟩),hv⟩

theorem Parallel.symm (h : Parallel δ r a b) : Parallel δ r b a := by
  intro f hf
  rcases h f hf with eq|p
  · exact Or.inl eq.symm
  exact Or.inr p.symm

theorem Minimum.kernels (m : Minimum δ r) (s : Simple δ) (h : Parallel δ r a b)
    (x y : Q) (eq : run δ a x = run δ a y) : run δ b x = run δ b y := by
  by_contra ne
  obtain ⟨f,hf,g⟩ := m.separates s ne
  apply g
  have hp := h f hf
  rw [run_cat,run_cat] at hp
  change (run δ f ∘ run δ b) x = (run δ f ∘ run δ b) y
  rcases hp with p|p
  · rw [← p,Function.comp_apply,Function.comp_apply,eq]
  exact p.2 x y

theorem kernel_card [Nonempty Q] {p q : Q → Q}
    (h : ∀ x y, p x = p y → q x = q y) :
    (colours q).card ≤ (colours p).card := by
  let g := q ∘ Function.invFun p
  refine (card_le_card (show colours q ⊆ (colours p).image g from ?_)).trans card_image_le
  intro z hz
  obtain ⟨x,rfl⟩ := mem_colours.mp hz
  exact mem_image.mpr ⟨p x,mem_colours.mpr ⟨x,rfl⟩,
    h _ _ (Function.invFun_eq ⟨x,rfl⟩)⟩

theorem Minimum.equal_rank (m : Minimum δ r) (s : Simple δ) (h : Parallel δ r a b) :
    rk δ a = rk δ b := by
  obtain ⟨f,hf⟩ := m.occurs
  obtain ⟨x,_,_⟩ := two.mp (m.lower.trans_eq hf.symm)
  have : Nonempty Q := ⟨x⟩
  exact le_antisymm (kernel_card (m.kernels s h.symm)) (kernel_card (m.kernels s h))

end Layers

end Cerny104

