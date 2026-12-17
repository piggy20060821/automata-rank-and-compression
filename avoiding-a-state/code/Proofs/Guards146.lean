/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import TestBoth146

/-!
# Transferable evidence for a missing output
-/

@[expose] public section

noncomputable section

namespace Cerny146

open Finset Cerny104 Cerny105 Cerny112

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {S P X Y D G Z : Finset Q} {x y z : Q} {a : A} {u v w : List A}
    {s t c d j k m n r h b g : ℕ}

/-- Some word of the stated cost leaves a member of P absent. -/
def Miss (δ : A → Q → Q) (P : Finset Q) (h : ℕ) : Prop :=
  ∃ u, List.length u ≤ h ∧ ¬ P ⊆ out δ u

theorem Miss.mono (m : Miss δ P h) (le : h ≤ n) : Miss δ P n := by
  obtain ⟨u,c,m⟩ := m
  exact ⟨u,c.trans le,m⟩

/-- The allowance is for interpreting an omission as well as reading the word. -/
structure Guard (δ : A → Q → Q) (P D : Finset Q) (w : List A) (t : ℕ) : Prop where
  small : w.length ≤ t
  use : ∀ b, ¬D ⊆ out δ (b++w) → Miss δ P (b.length+t)

theorem Guard.wait (h : Guard δ P D w t) (l : t ≤ s) : Guard δ P D w s :=
  ⟨h.small.trans l,fun b n ↦ (h.use b n).mono (Nat.add_le_add_left l b.length)⟩

theorem Guard.start (δ : A → Q → Q) (P : Finset Q) : Guard δ P P [] 0 where
  small := le_rfl
  use b h := ⟨b,Nat.le_refl _,by simpa using h⟩

theorem Guard.add (h : Guard δ P D w t) (xq : x ∈ go δ P u)
    (cost : u.length ≤ j) :
    Guard δ P (insert (run δ w x) D) (u++w) (t+j) := by
  refine ⟨by rw [List.length_append]; have := h.small; omega,?_⟩
  intro b no
  by_cases old : D ⊆ out δ ((b++u)++w)
  · have miss : ¬ P ⊆ out δ b := by
      intro good
      apply no
      rw [← List.append_assoc]
      apply insert_subset _ old
      rw [out_append,out_append]
      exact run_mem (go_mono δ good u xq) δ w
    exact ⟨b,by omega,miss⟩
  exact (h.use (b++u) old).mono (by rw [List.length_append]; omega)

theorem Guard.expand (h : Guard δ P D w t) (root : Root δ P)
    (room : D.card < (out δ w).card)
    (price : Fintype.card Q + D.card < (out δ w).card + P.card + j) :
    ∃ w' D', Guard δ P D' w' (t+j) ∧ D.card < D'.card := by
  let B := ball δ P j
  by_cases e : ∃ x ∈ B, run δ w x ∉ D
  · obtain ⟨x,mx,e⟩ := e
    obtain ⟨u,d,m⟩ := mem_ball.mp mx
    exact ⟨_,_,h.add m d,by rw [card_insert_of_notMem e]; omega⟩
  push Not at e
  have sb : B.image (run δ w) ⊆ D := by
    intro y hy
    obtain ⟨x,mx,rfl⟩ := mem_image.mp hy
    exact e x mx
  have all : out δ w ⊆ D ∪ (univ \ B).image (run δ w) := by
    intro y hy
    obtain ⟨x,mx,rfl⟩ := mem_go.mp hy
    by_cases v : x ∈ B
    · exact mem_union_left _ (e x v)
    exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨mx,v⟩))
  have b := (card_le_card all).trans (card_union_le ..)
  have a : ((univ \ B).image (run δ w)).card ≤ (univ \ B).card := card_image_le
  have g := card_sdiff_add_card_eq_card (subset_univ B)
  rw [card_univ] at g
  have small : ¬ univ ⊆ B := by
    intro m
    have l : (out δ w).card ≤ D.card := card_le_card ((image_subset_image m).trans sb)
    omega
  obtain ⟨x,_,hx⟩ := not_subset.mp small
  obtain ⟨v,dv⟩ := root x
  have c : P.card + j ≤ B.card := ball_growth ⟨v,fun h ↦ hx (h dv)⟩
  omega

theorem Guard.close (h : Guard δ P D w t) (possible : CanMiss δ P) (v : List A)
    (rank : (out δ v).card ≤ r) (target : r ≤ D.card) (rn : r ≤ Fintype.card Q) :
    Miss δ P (v.length + t + (Fintype.card Q-r+1)) := by
  rcases rank.eq_or_lt with e|lt
  · obtain ⟨b,d,z|z⟩ := short_bridge possible (rank.trans target) w
    · exact ⟨v++b,by rw [List.length_append]; omega,by rwa [out_append]⟩
    have u := h.use (v++b) (by rwa [List.append_assoc,out_append])
    exact u.mono (by rw [List.length_append]; omega)
  have le : (out δ (v++w)).card ≤ (out δ v).card := by
    rw [out_append]
    exact go_le ..
  exact (h.use v fun sub ↦ by have := card_le_card sub; omega).mono (by omega)

#print axioms Guard.expand
#print axioms Guard.close

end Cerny146
