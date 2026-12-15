/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MinimumTests104

/-!
# One step of the sharp exponential count on word images
-/

@[expose] public section

noncomputable section

namespace Cerny104

namespace Layers
open Finset Design

variable {Q A : Type*} [DecidableEq Q] [Fintype Q] {δ : A → Q → Q}
  {r : ℕ} {a b v f : List A}

omit [Fintype Q] in
lemma reserve {X Y U : Finset Q} (p : Q → Q) (u : X ⊆ U) (v : Y ⊆ U)
    {c d : Q} (ne : c ≠ d) (hc : ∀ x ∈ X, p x = c) (hd : ∀ y ∈ Y, p y = d) :
    X.card + Y.card + (U.image p).card ≤ U.card + 2 := by
  have sep : Disjoint X Y := disjoint_left.mpr fun x hx hy ↦ ne ((hc x hx).symm.trans (hd x hy))
  have rest : (U \ (X ∪ Y)).card + (X.card + Y.card) = U.card := by
    rw [← card_union_of_disjoint sep]
    exact card_sdiff_add_card_eq_card (union_subset u v)
  have cover : U.image p ⊆ insert c (insert d ((U \ (X ∪ Y)).image p)) := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    by_cases h : x ∈ X
    · rw [hc x h]; exact mem_insert_self _ _
    by_cases k : x ∈ Y
    · rw [hd x k]; exact mem_insert_of_mem (mem_insert_self _ _)
    exact mem_insert_of_mem (mem_insert_of_mem
      (mem_image.mpr ⟨x,mem_sdiff.mpr ⟨hx,fun j ↦ (mem_union.mp j).elim h k⟩,rfl⟩))
  have h₁ := card_le_card cover
  have h₂ := card_insert_le c (insert d ((U \ (X ∪ Y)).image p))
  have h₃ := card_insert_le d ((U \ (X ∪ Y)).image p)
  have h₄ : ((U \ (X ∪ Y)).image p).card ≤ (U \ (X ∪ Y)).card := card_image_le
  omega

theorem Minimum.growth (m : Minimum δ r) (s : Simple δ) (h : Parallel δ r a b)
    (ne : run δ (a++v) ≠ run δ (b++v)) :
    2*rk δ (a++v) + r ≤ rk δ v + 2 := by
  have p := m.prop h v
  obtain ⟨x,hx⟩ := Function.ne_iff.mp ne
  obtain ⟨f,hf,dist⟩ := m.separates s hx
  have hi : 1 < rk δ (v++f) := by
    apply two.mpr
    rw [run_cat,run_cat] at dist
    rw [run_cat]
    exact ⟨_,_,dist⟩
  have count := m.rank_suffix hf hi
  change (colours (run δ (v++f))).card = r at count
  rw [colours_cat] at count
  have tests := p f hf
  rw [run_cat δ (a++v),run_cat δ (b++v)] at tests
  rcases tests with ev|⟨ca,cb⟩
  · exact (dist (congrFun ev x)).elim
  have cover (u : List A) : colours (run δ (u++v)) ⊆ colours (run δ v) := by
    rw [run_cat]
    exact colours_sub _ _
  have equal {w : List A} (e : ∀ x y, (run δ f ∘ run δ w) x = (run δ f ∘ run δ w) y) :
      ∀ z ∈ colours (run δ w), run δ f z = run δ f (run δ w x) := by
    intro z hz
    obtain ⟨j,rfl⟩ := mem_colours.mp hz
    exact e j x
  have c := reserve (run δ f) (cover a) (cover b) dist (equal ca) (equal cb)
  rw [count] at c
  change rk δ (a++v) + rk δ (b++v) + r ≤ rk δ v + 2 at c
  rw [m.equal_rank s p] at c ⊢
  omega

end Layers

end Cerny104

