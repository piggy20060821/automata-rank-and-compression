/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Steer132
public import Escape132

/-!
# Finding two antecedents at a fresh output with an explicit price
-/

@[expose] public section

noncomputable section

namespace Cerny132

open Finset Cerny104 Cerny105 Cerny106

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {x y z : Q} {t u v w f : List A} {C I J R S T Y Z : Finset Q}
    {r i j k K q e B n : ℕ}

theorem fits_tail (h : out δ t = C) (u : List A) : Fits δ C (u++t) := by
  unfold Fits
  rw [go_append]
  exact (go_sub ..).trans h.subset

omit [Fintype Q] in
theorem no_double (s : Fits δ C w) (b : ∀ y ∈ C, mass δ C w y < 2) :
    go δ C w = C := by
  apply eq_of_subset_of_card_le s
  refine le_of_eq (card_image_iff.mpr ?_).symm
  intro x hx y hy e
  have small : (cell δ C w (run δ w x)).card ≤ 1 := Nat.le_of_lt_succ (b _ (s.run hx))
  exact card_le_one.mp small _ (in_cell.mpr ⟨hx,rfl⟩) _ (in_cell.mpr ⟨hy,e.symm⟩)

omit [Fintype Q] in
theorem carry_load (δ : A → Q → Q) (C : Finset Q) (u w : List A) (y : Q) :
    mass δ C u y ≤ mass δ C (u++w) (run δ w y) := by
  apply card_le_card
  intro x hx
  obtain ⟨a,b⟩ := in_cell.mp hx
  exact in_cell.mpr ⟨a,by rw [run_cat,Function.comp_apply,b]⟩

theorem first_double (M : Minimum δ r) (ht : out δ t = C) (s : go δ C t = C)
    (k : r < C.card) :
    ∃ b : List A, Fits δ C b ∧ b.length ≤ Fintype.card Q - C.card + 1 + t.length ∧
      ∃ z ∈ C, 2 ≤ mass δ C b z := by
  by_contra! no
  have flat (u : List A) (l : u.length ≤ Fintype.card Q - C.card + 1) :
      go δ C (u++t) = C := by
    have fits := fits_tail ht u
    apply no_double fits
    exact no _ fits (by rw [List.length_append]; exact Nat.add_le_add_right l _)
  obtain ⟨f,hf⟩ := M.hit
  have sub := escape_kernel s flat f
  rw [go_append] at sub
  exact k.not_ge ((card_le_card sub).trans
    ((go_le ..).trans ((card_le_card (go_sub ..)).trans hf.le)))

theorem Capacity.launch (P : Capacity δ C r K) (ht : out δ t = C) (st : go δ C t = C)
    (k : r < C.card) (a : Fits δ C w) (h : Filled δ C K w Y) (j : Y.card < r) :
    ∃ u : List A, Fits δ C u ∧ u.length ≤ Fintype.card Q - C.card + 1 + t.length + Y.card ∧
      ∃ y ∉ Y, 2 ≤ mass δ C (u++w) y := by
  by_cases b : ∃ y ∉ Y, 2 ≤ mass δ C w y
  · exact ⟨[],fits_nil _ _,Nat.zero_le _,b⟩
  push Not at b
  obtain ⟨d,ad,ld,z,hz,m⟩ := first_double P.hub.mn ht st k
  obtain ⟨v,s,l,g⟩ := P.steer_tail h a (fun y y' ↦ Nat.le_of_lt_succ (b y y')) j hz
  refine ⟨d++v,ad.cat s.fits,by rw [List.length_append]; exact Nat.add_le_add ld l,
    run δ w (run δ v z),(in_rest.mp g).2,?_⟩
  exact (m.trans (carry_load δ C d v z)).trans (carry_load ..)

end Cerny132
